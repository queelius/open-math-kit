"""Configurable Lean 4 submission guard and public-repository hygiene scanner.

Designed to generalize across formal-mathematics platforms without hardcoding
any single namespace (such as ``PEqualNP.Outside`` or ``OMA``). Policies are
explicit dataclasses, with ready-to-use presets for common submission rules.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Sequence


@dataclass(frozen=True)
class HygieneFinding:
    """Single rule violation found during Lean or repository hygiene checking."""

    rule: str
    message: str
    line: int | None = None
    path: str | None = None


@dataclass(frozen=True)
class HygieneReport:
    """Aggregate result of a hygiene check."""

    ok: bool
    findings: tuple[HygieneFinding, ...] = ()
    bytes_checked: int = 0
    lines_checked: int = 0


DEFAULT_FORBIDDEN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "opaque",
    "macro",
    "syntax",
    "elab",
    "initialize",
    "run_cmd",
)

DEFAULT_ALLOWED_SET_OPTIONS: frozenset[str] = frozenset(
    {
        "maxHeartbeats",
        "maxRecDepth",
        "synthInstance.maxHeartbeats",
        "synthInstance.maxSize",
    }
)


@dataclass(frozen=True)
class HygienePolicy:
    """Configurable static guard for Lean 4 proof submissions.

    Notes
    -----
    Static text checks are a *fast pre-flight hygiene gate*, not a replacement
    for kernel verification (``lean`` + ``#print axioms`` + ``lean4checker``).
    """

    forbidden_tokens: tuple[str, ...] = DEFAULT_FORBIDDEN_TOKENS
    forbid_hash_commands: bool = True
    forbid_decide_true_attr: bool = True
    forbid_double_quotes: bool = False
    forbid_notation: bool = False
    forbid_attribute_cmd: bool = False
    allowed_set_options: frozenset[str] = DEFAULT_ALLOWED_SET_OPTIONS
    max_bytes: int | None = None
    max_lines: int | None = None
    max_numeral_digits: int | None = None
    required_theorem_pattern: str | None = None
    extra_forbidden_regexes: tuple[tuple[str, str], ...] = ()


STRICT_PRESET = HygienePolicy(
    forbid_hash_commands=True,
    forbid_decide_true_attr=True,
    forbid_double_quotes=False,
    forbid_notation=True,
    forbid_attribute_cmd=True,
    max_bytes=2_000_000,
)

PEQUALNP_PRESET = HygienePolicy(
    forbid_hash_commands=True,
    forbid_decide_true_attr=True,
    forbid_double_quotes=False,
    max_bytes=5_000_000,
    required_theorem_pattern=r"\btheorem\s+PEqualNP\.Outside\.\w+",
)

LEFTTOSOLVE_PRESET = HygienePolicy(
    forbid_hash_commands=True,
    forbid_decide_true_attr=True,
    forbid_double_quotes=True,
    forbid_notation=True,
    forbid_attribute_cmd=True,
    max_bytes=2_000_000,
    required_theorem_pattern=r"\btheorem\s+OMA\.(solution|disproof)\b",
)


def strip_lean_comments(source: str, *, preserve_strings: bool = True) -> str:
    """Strip Lean 4 ``--`` line comments and nested ``/- ... -/`` block comments.

    Preserves newline positions so line numbers remain accurate for diagnostics.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(source[i : i + 2] if preserve_strings else "  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append('"' if preserve_strings else " ")
                i += 1
                continue
            out.append(ch if (preserve_strings or ch == "\n") else " ")
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append('"' if preserve_strings else " ")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            # Line comment until newline
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        out.append(ch)
        i += 1

    return "".join(out)


_SET_OPTION_RE = re.compile(r"\bset_option\s+([A-Za-z0-9_.]+)")
_HASH_CMD_RE = re.compile(
    r"(?m)^\s*#(eval|print|check|reduce|synth|exit|guard|guard_msgs|align|lint|help|where|find)\b"
)
_DECIDE_TRUE_RE = re.compile(r"\bdecide\s*:=\s*true\b")
_NUMERAL_RE = re.compile(r"(?<![A-Za-z0-9_])(?:0[xX][0-9a-fA-F_]+|[0-9][0-9_]*)")


def check_lean_source(
    source: str,
    policy: HygienePolicy = HygienePolicy(),
    *,
    path: str | None = None,
) -> HygieneReport:
    """Check Lean 4 source text against a ``HygienePolicy``."""
    findings: list[HygieneFinding] = []
    raw_bytes = len(source.encode("utf-8"))
    lines = source.splitlines()

    if policy.max_bytes is not None and raw_bytes > policy.max_bytes:
        findings.append(
            HygieneFinding(
                rule="max_bytes",
                message=f"file is {raw_bytes} bytes, exceeding limit of {policy.max_bytes}",
                path=path,
            )
        )

    if policy.max_lines is not None and len(lines) > policy.max_lines:
        findings.append(
            HygieneFinding(
                rule="max_lines",
                message=f"file has {len(lines)} lines, exceeding limit of {policy.max_lines}",
                path=path,
            )
        )

    if policy.forbid_double_quotes and '"' in source:
        for idx, line in enumerate(lines, start=1):
            if '"' in line:
                findings.append(
                    HygieneFinding(
                        rule="forbid_double_quotes",
                        message="double-quote character is forbidden by policy",
                        line=idx,
                        path=path,
                    )
                )
                break

    code = strip_lean_comments(source, preserve_strings=False)
    code_lines = code.splitlines()

    tokens_to_check = list(policy.forbidden_tokens)
    if policy.forbid_notation and "notation" not in tokens_to_check:
        tokens_to_check.append("notation")
    if policy.forbid_attribute_cmd and "attribute" not in tokens_to_check:
        tokens_to_check.append("attribute")

    for tok in tokens_to_check:
        pattern = re.compile(rf"(?<![A-Za-z0-9_'.]){re.escape(tok)}(?![A-Za-z0-9_'])")
        for idx, line in enumerate(code_lines, start=1):
            if pattern.search(line):
                findings.append(
                    HygieneFinding(
                        rule=f"forbidden_token:{tok}",
                        message=f"forbidden token '{tok}' found",
                        line=idx,
                        path=path,
                    )
                )

    if policy.forbid_decide_true_attr:
        for idx, line in enumerate(code_lines, start=1):
            if _DECIDE_TRUE_RE.search(line):
                findings.append(
                    HygieneFinding(
                        rule="forbid_decide_true",
                        message="'decide := true' is forbidden by policy",
                        line=idx,
                        path=path,
                    )
                )

    if policy.forbid_hash_commands:
        for m in _HASH_CMD_RE.finditer(code):
            line_no = code.count("\n", 0, m.start()) + 1
            findings.append(
                HygieneFinding(
                    rule="forbid_hash_command",
                    message=f"top-level command '#{m.group(1)}' is forbidden by policy",
                    line=line_no,
                    path=path,
                )
            )

    for idx, line in enumerate(code_lines, start=1):
        for m in _SET_OPTION_RE.finditer(line):
            opt = m.group(1)
            if opt not in policy.allowed_set_options:
                findings.append(
                    HygieneFinding(
                        rule="disallowed_set_option",
                        message=f"set_option '{opt}' is not in allowed set",
                        line=idx,
                        path=path,
                    )
                )

    if policy.max_numeral_digits is not None:
        for idx, line in enumerate(code_lines, start=1):
            for m in _NUMERAL_RE.finditer(line):
                raw_num = m.group(0).replace("_", "")
                digits = raw_num[2:] if raw_num.lower().startswith("0x") else raw_num
                if len(digits) > policy.max_numeral_digits:
                    findings.append(
                        HygieneFinding(
                            rule="max_numeral_digits",
                            message=(
                                f"numeric literal with {len(digits)} digits exceeds "
                                f"limit of {policy.max_numeral_digits}"
                            ),
                            line=idx,
                            path=path,
                        )
                    )

    if policy.required_theorem_pattern is not None:
        if not re.search(policy.required_theorem_pattern, code):
            findings.append(
                HygieneFinding(
                    rule="required_theorem_pattern",
                    message=(
                        f"source does not match required theorem pattern: "
                        f"{policy.required_theorem_pattern}"
                    ),
                    path=path,
                )
            )

    for rule_name, regex in policy.extra_forbidden_regexes:
        comp = re.compile(regex)
        for idx, line in enumerate(code_lines, start=1):
            if comp.search(line):
                findings.append(
                    HygieneFinding(
                        rule=rule_name,
                        message=f"matched forbidden pattern '{rule_name}'",
                        line=idx,
                        path=path,
                    )
                )

    return HygieneReport(
        ok=len(findings) == 0,
        findings=tuple(findings),
        bytes_checked=raw_bytes,
        lines_checked=len(lines),
    )


def check_lean_file(
    lean_file: Path,
    policy: HygienePolicy = HygienePolicy(),
) -> HygieneReport:
    """Read a Lean 4 file from disk and check it against ``policy``."""
    path = Path(lean_file)
    source = path.read_text(encoding="utf-8")
    return check_lean_source(source, policy=policy, path=str(path))


# Generic public-repository hygiene scanner (personal paths & common token shapes).
DEFAULT_REPO_DENY_PATTERNS: tuple[tuple[str, str], ...] = (
    ("abs_home_path", r"(?<![A-Za-z0-9_])/(?:home|Users)/[A-Za-z0-9._-]+/"),
    ("abs_scratch_path", r"(?<![A-Za-z0-9_])/scratch/[A-Za-z0-9._-]+/"),
    ("github_pat", r"\b(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{30,}\b"),
    ("github_fine_pat", r"\bgithub_pat_[A-Za-z0-9_]{30,}\b"),
    ("private_key_header", r"-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----"),
    ("aws_access_key", r"\bAKIA[0-9A-Z]{16}\b"),
)

DEFAULT_SKIP_DIRS: frozenset[str] = frozenset(
    {".git", ".venv", "venv", "__pycache__", ".pytest_cache", ".mypy_cache", "node_modules", "build", "dist"}
)


def scan_repo_hygiene(
    root: Path,
    *,
    deny_patterns: Sequence[tuple[str, str]] = DEFAULT_REPO_DENY_PATTERNS,
    skip_dirs: Iterable[str] = DEFAULT_SKIP_DIRS,
    extra_skip_paths: Iterable[str] = (),
) -> HygieneReport:
    """Scan a repository tree for leaked local paths, keys, or tokens."""
    root_path = Path(root).resolve()
    skip_dir_set = set(skip_dirs)
    skip_rel_set = {p.strip("/") for p in extra_skip_paths}
    compiled = [(name, re.compile(pat)) for name, pat in deny_patterns]

    findings: list[HygieneFinding] = []
    total_bytes = 0
    total_lines = 0

    for path in sorted(root_path.rglob("*")):
        if path.is_dir():
            continue
        rel_parts = path.relative_to(root_path).parts
        if any(part in skip_dir_set for part in rel_parts):
            continue
        rel_posix = path.relative_to(root_path).as_posix()
        if rel_posix in skip_rel_set:
            continue
        try:
            raw = path.read_bytes()
        except OSError:
            continue
        if b"\x00" in raw:
            continue  # Skip binary files
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            continue

        total_bytes += len(raw)
        lines = text.splitlines()
        total_lines += len(lines)
        for idx, line in enumerate(lines, start=1):
            for name, regex in compiled:
                if regex.search(line):
                    findings.append(
                        HygieneFinding(
                            rule=name,
                            message=f"matched hygiene deny pattern '{name}'",
                            line=idx,
                            path=rel_posix,
                        )
                    )

    return HygieneReport(
        ok=len(findings) == 0,
        findings=tuple(findings),
        bytes_checked=total_bytes,
        lines_checked=total_lines,
    )
