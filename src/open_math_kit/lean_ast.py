"""Environment/AST-level Lean 4 declaration auditor.

Wraps ``lean/AuditDecl.lean`` to inspect an elaborated ``Lean.Environment``
directly via ``Lean.collectAxioms`` rather than scraping ``#print axioms``
text logs.

Key security and soundness properties:
- **Immune to ``run_cmd logInfo`` spoofing**: axioms, declaration kind, type,
  and direct dependencies are extracted from kernel ``ConstantInfo`` objects,
  and elaboration messages are never trusted as axiom evidence.
- **Nonce-authenticated output channel**: live runs pass a fresh cryptographic
  nonce and require *exactly one* matching ``OPEN_MATH_KIT_AUDIT <nonce>``
  line on stdout, defeating forged ``IO.println`` injections.
- **Subset axiom semantics**: accepts 0-axiom and strict-subset proofs
  (``axioms <= {"propext", "Classical.choice", "Quot.sound"}`` by default).
- **Explicit sorry & statement-identity checks**: rejects ``contains_sorry``,
  optional ``expected_type`` mismatches, non-theorem declarations when
  ``require_theorem=True``, and forbidden direct dependencies.
"""

from __future__ import annotations

import json
import os
import re
import secrets
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Iterable, Mapping

from open_math_kit.axioms import STANDARD_AXIOMS

AUDIT_LINE_PREFIX = "OPEN_MATH_KIT_AUDIT"
_WHITESPACE_RE = re.compile(r"\s+")


def default_audit_script() -> Path:
    """Return the path to the bundled ``lean/AuditDecl.lean`` metaprogram."""
    return Path(__file__).resolve().parents[2] / "lean" / "AuditDecl.lean"


@dataclass(frozen=True)
class DeclAuditRecord:
    """Structured declaration facts emitted by ``lean/AuditDecl.lean``."""

    name: str
    type: str
    axioms: frozenset[str]
    direct_deps: frozenset[str]
    contains_sorry: bool
    kind: str = "theorem"


@dataclass(frozen=True)
class DeclAuditResult:
    """Verification verdict for a single audited Lean 4 declaration."""

    ok: bool
    record: DeclAuditRecord | None
    allowed_axioms: frozenset[str]
    disallowed_axioms: frozenset[str]
    reasons: tuple[str, ...] = ()
    stdout: str = ""
    stderr: str = ""
    returncode: int = 0
    duration_sec: float = 0.0

    @property
    def reason(self) -> str:
        return "; ".join(self.reasons) if self.reasons else "ok"

    def to_dict(self) -> dict[str, Any]:
        rec = self.record
        return {
            "ok": self.ok,
            "name": rec.name if rec is not None else None,
            "kind": rec.kind if rec is not None else None,
            "type": rec.type if rec is not None else None,
            "axioms": sorted(rec.axioms) if rec is not None else [],
            "disallowed_axioms": sorted(self.disallowed_axioms),
            "direct_deps": sorted(rec.direct_deps) if rec is not None else [],
            "contains_sorry": rec.contains_sorry if rec is not None else None,
            "reasons": list(self.reasons),
            "returncode": self.returncode,
        }


def normalize_type_text(text: str) -> str:
    """Collapse whitespace runs for whitespace-insensitive type comparisons."""
    return _WHITESPACE_RE.sub(" ", text).strip()


def _require_str(obj: Mapping[str, Any], key: str) -> str:
    val = obj.get(key)
    if not isinstance(val, str) or not val:
        raise ValueError(f"audit JSON requires non-empty string field {key!r}")
    return val


def _require_str_list(obj: Mapping[str, Any], key: str) -> frozenset[str]:
    val = obj.get(key)
    if not isinstance(val, list) or any(not isinstance(item, str) or not item for item in val):
        raise ValueError(f"audit JSON requires list-of-strings field {key!r}")
    return frozenset(val)


def parse_audit_json(payload: str | Mapping[str, Any]) -> DeclAuditRecord:
    """Parse and strictly validate a structured audit JSON object."""
    if isinstance(payload, str):
        try:
            data = json.loads(payload)
        except json.JSONDecodeError as exc:
            raise ValueError(f"invalid audit JSON: {exc}") from exc
    elif isinstance(payload, Mapping):
        data = payload
    else:
        raise ValueError("audit payload must be a JSON string or mapping")

    if not isinstance(data, Mapping):
        raise ValueError("audit JSON must be an object")

    name = _require_str(data, "name")
    type_str = _require_str(data, "type")
    axioms = _require_str_list(data, "axioms")
    direct_deps = _require_str_list(data, "direct_deps")

    contains_sorry = data.get("contains_sorry")
    if type(contains_sorry) is not bool:
        raise ValueError("audit JSON requires boolean field 'contains_sorry'")

    kind_raw = data.get("kind", "theorem")
    if not isinstance(kind_raw, str) or not kind_raw:
        raise ValueError("audit JSON field 'kind' must be a non-empty string")

    return DeclAuditRecord(
        name=name,
        type=type_str,
        axioms=axioms,
        direct_deps=direct_deps,
        contains_sorry=contains_sorry,
        kind=kind_raw,
    )


def extract_audit_record(output: str, *, nonce: str | None = None) -> DeclAuditRecord:
    """Extract the single authoritative ``DeclAuditRecord`` from Lean stdout.

    - When ``nonce`` is supplied, requires *exactly one* line starting with
      ``OPEN_MATH_KIT_AUDIT <nonce> ``. Any spoofed ``logInfo`` or forged
      ``IO.println`` lines without the matching nonce are ignored, and
      duplicate nonce lines fail closed.
    - When ``nonce`` is ``None``, accepts either a single
      ``OPEN_MATH_KIT_AUDIT <token> <json>`` line or a single raw JSON object
      (either the whole trimmed output or a single ``{...}`` line). Multiple
      candidate JSON lines fail closed.
    """
    lines = output.splitlines()

    if nonce is not None:
        prefix = f"{AUDIT_LINE_PREFIX} {nonce} "
        matches = [line[len(prefix) :] for line in lines if line.startswith(prefix)]
        if len(matches) == 0:
            raise ValueError("missing nonce-authenticated audit record in output")
        if len(matches) > 1:
            raise ValueError(
                f"expected 1 nonce-authenticated audit record, found {len(matches)}"
            )
        return parse_audit_json(matches[0])

    # Nonce-free mode: check prefixed lines first.
    prefixed = [line for line in lines if line.startswith(f"{AUDIT_LINE_PREFIX} ")]
    if prefixed:
        if len(prefixed) > 1:
            raise ValueError(f"ambiguous audit output: found {len(prefixed)} audit lines")
        parts = prefixed[0].split(" ", 2)
        if len(parts) != 3:
            raise ValueError("malformed prefixed audit line")
        return parse_audit_json(parts[2])

    stripped = output.strip()
    if not stripped:
        raise ValueError("empty audit output")

    if stripped.startswith("{") and stripped.endswith("}"):
        try:
            return parse_audit_json(stripped)
        except ValueError:
            pass

    json_lines = [line.strip() for line in lines if line.strip().startswith("{")]
    if len(json_lines) == 0:
        raise ValueError("no structured audit JSON found in output")
    if len(json_lines) > 1:
        raise ValueError(
            f"ambiguous audit output: found {len(json_lines)} JSON object lines"
        )
    return parse_audit_json(json_lines[0])


def evaluate_audit_record(
    record: DeclAuditRecord,
    *,
    expected_name: str | None = None,
    expected_type: str | None = None,
    strict_type_match: bool = False,
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    require_theorem: bool = False,
    forbidden_deps: Iterable[str] = (),
) -> DeclAuditResult:
    """Validate a ``DeclAuditRecord`` against soundness and statement policies."""
    allowed_set = frozenset(allowed_axioms)
    disallowed = record.axioms - allowed_set
    reasons: list[str] = []

    if expected_name is not None and record.name != expected_name:
        reasons.append(f"declaration name mismatch: expected '{expected_name}', got '{record.name}'")

    if require_theorem and record.kind != "theorem":
        reasons.append(f"declaration '{record.name}' has kind '{record.kind}', expected 'theorem'")

    if record.contains_sorry:
        reasons.append(f"declaration '{record.name}' contains sorry")

    if disallowed:
        bad = ", ".join(sorted(disallowed))
        reasons.append(f"disallowed axioms: {bad}")

    if expected_type is not None:
        if strict_type_match:
            if record.type != expected_type:
                reasons.append(
                    f"declaration type mismatch (strict): expected {expected_type!r}, got {record.type!r}"
                )
        else:
            if normalize_type_text(record.type) != normalize_type_text(expected_type):
                reasons.append(
                    f"declaration type mismatch: expected {expected_type!r}, got {record.type!r}"
                )

    forbidden_set = frozenset(forbidden_deps)
    if forbidden_set:
        hit_deps = record.direct_deps & forbidden_set
        if hit_deps:
            bad_deps = ", ".join(sorted(hit_deps))
            reasons.append(f"forbidden direct dependencies: {bad_deps}")

    return DeclAuditResult(
        ok=len(reasons) == 0,
        record=record,
        allowed_axioms=allowed_set,
        disallowed_axioms=disallowed,
        reasons=tuple(reasons),
    )


def audit_declaration_output(
    output: str,
    *,
    nonce: str | None = None,
    expected_name: str | None = None,
    expected_type: str | None = None,
    strict_type_match: bool = False,
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    require_theorem: bool = False,
    forbidden_deps: Iterable[str] = (),
) -> DeclAuditResult:
    """Parse Lean auditor output and evaluate all soundness checks (fail closed)."""
    allowed_set = frozenset(allowed_axioms)
    try:
        record = extract_audit_record(output, nonce=nonce)
    except ValueError as exc:
        return DeclAuditResult(
            ok=False,
            record=None,
            allowed_axioms=allowed_set,
            disallowed_axioms=frozenset(),
            reasons=(str(exc),),
            stdout=output,
            returncode=1,
        )

    res = evaluate_audit_record(
        record,
        expected_name=expected_name,
        expected_type=expected_type,
        strict_type_match=strict_type_match,
        allowed_axioms=allowed_set,
        require_theorem=require_theorem,
        forbidden_deps=forbidden_deps,
    )
    return DeclAuditResult(
        ok=res.ok,
        record=res.record,
        allowed_axioms=res.allowed_axioms,
        disallowed_axioms=res.disallowed_axioms,
        reasons=res.reasons,
        stdout=output,
        returncode=0 if res.ok else 1,
    )


def build_audit_decl_cmd(
    target: str | Path,
    decl_name: str,
    *,
    mode: str = "file",
    nonce: str | None = None,
    audit_script: Path | None = None,
    lake_bin: str | None = None,
    lean_bin: str | None = None,
    use_lake_env: bool = True,
) -> list[str]:
    """Build a quote-safe command vector to run ``lean/AuditDecl.lean``."""
    if mode not in {"file", "module"}:
        raise ValueError(f"mode must be 'file' or 'module', got {mode!r}")
    if not decl_name:
        raise ValueError("decl_name must be non-empty")

    script = Path(audit_script) if audit_script is not None else default_audit_script()
    lake_exe = lake_bin or os.environ.get("OPEN_MATH_KIT_LAKE", "lake")
    lean_exe = lean_bin or os.environ.get("OPEN_MATH_KIT_LEAN", "lean")

    if use_lake_env:
        cmd = [lake_exe, "env", lean_exe, "--run", str(script), mode, str(target), decl_name]
    else:
        cmd = [lean_exe, "--run", str(script), mode, str(target), decl_name]

    if nonce is not None:
        cmd.append(nonce)
    return cmd


def audit_declaration(
    target: str | Path,
    decl_name: str,
    *,
    mode: str = "file",
    project_root: Path | None = None,
    expected_type: str | None = None,
    strict_type_match: bool = False,
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    require_theorem: bool = False,
    forbidden_deps: Iterable[str] = (),
    audit_script: Path | None = None,
    lake_bin: str | None = None,
    lean_bin: str | None = None,
    use_lake_env: bool = True,
    timeout_sec: float = 600.0,
    env: Mapping[str, str] | None = None,
    nonce: str | None = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> DeclAuditResult:
    """Run ``lean/AuditDecl.lean`` against a Lean file or module and verify the result.

    Uses a per-run cryptographic nonce by default so candidate files cannot
    forge stdout lines or spoof ``#print axioms`` output via ``run_cmd logInfo``.
    """
    allowed_set = frozenset(allowed_axioms)
    script = Path(audit_script) if audit_script is not None else default_audit_script()
    run_nonce = nonce if nonce is not None else secrets.token_hex(16)

    cmd = build_audit_decl_cmd(
        target,
        decl_name,
        mode=mode,
        nonce=run_nonce,
        audit_script=script,
        lake_bin=lake_bin,
        lean_bin=lean_bin,
        use_lake_env=use_lake_env,
    )

    t0 = time.monotonic()
    try:
        proc = runner(
            cmd,
            cwd=str(project_root) if project_root is not None else None,
            env=dict(env) if env is not None else None,
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return DeclAuditResult(
            ok=False,
            record=None,
            allowed_axioms=allowed_set,
            disallowed_axioms=frozenset(),
            reasons=(f"Lean declaration audit timed out after {timeout_sec}s",),
            returncode=124,
            duration_sec=time.monotonic() - t0,
        )
    except OSError as exc:
        return DeclAuditResult(
            ok=False,
            record=None,
            allowed_axioms=allowed_set,
            disallowed_axioms=frozenset(),
            reasons=(f"failed to invoke Lean auditor: {exc}",),
            returncode=127,
            duration_sec=time.monotonic() - t0,
        )

    dt = time.monotonic() - t0
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip().splitlines()
        msg = f"Lean auditor exited with status {proc.returncode}"
        if detail:
            msg += f": {detail[0]}"
        return DeclAuditResult(
            ok=False,
            record=None,
            allowed_axioms=allowed_set,
            disallowed_axioms=frozenset(),
            reasons=(msg,),
            stdout=proc.stdout,
            stderr=proc.stderr,
            returncode=proc.returncode,
            duration_sec=dt,
        )

    eval_res = audit_declaration_output(
        proc.stdout,
        nonce=run_nonce,
        expected_name=decl_name,
        expected_type=expected_type,
        strict_type_match=strict_type_match,
        allowed_axioms=allowed_set,
        require_theorem=require_theorem,
        forbidden_deps=forbidden_deps,
    )
    return DeclAuditResult(
        ok=eval_res.ok,
        record=eval_res.record,
        allowed_axioms=eval_res.allowed_axioms,
        disallowed_axioms=eval_res.disallowed_axioms,
        reasons=eval_res.reasons,
        stdout=proc.stdout,
        stderr=proc.stderr,
        returncode=0 if eval_res.ok else 1,
        duration_sec=dt,
    )
