"""Lean 4 declaration auditor and proof-vs-statement checker.

Wraps ``lean/AuditDecl.lean``. A candidate ``.lean`` file can run arbitrary
code while it is elaborated, so the candidate is never elaborated in the
auditing process:

1. **Compile** (untrusted, separate process): ``lean -o`` builds the candidate
   into an ``.olean`` in a fresh temporary directory. Its output is ignored.
2. **Audit** (separate process that runs no candidate code): ``AuditDecl.lean``
   reads untrusted ``.olean`` files as data (``readModuleData``, no environment
   extensions), re-checks every non-toolchain constant with the kernel
   (``Lean.Environment.replay``), requires the kernel's environment to match the
   ``.olean`` constant for constant, then reports axioms, the target's exact
   type, and optionally a structural *statement closure*.

``check_proof_against_statement`` audits a trusted statement file and a
candidate proof file the same way and requires identical statement closures:
the target's type and every definition it depends on must match ``Expr`` for
``Expr``. Declared *holes* (``def answer : Nat := sorry``) must be filled with
a natural-number literal.

Limits (see README, "Threat model"): the compile step runs candidate code with
the caller's privileges and must be sandboxed (no write access to the toolchain
or to this package) when candidates are untrusted; a hand-crafted ``.olean``
could target memory safety of Lean's ``.olean`` loader. For adversarial,
public judging prefer running the compile step in a separate CI job or
container, or Lean FRO's ``comparator``.
"""

from __future__ import annotations

import json
import os
import re
import secrets
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Iterable, Mapping, Sequence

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
    candidate_axioms: frozenset[str] = frozenset()
    type_repr: str | None = None
    replayed: int | None = None
    closure: Mapping[str, str] | None = None
    holes: Mapping[str, "HoleInfo"] = field(default_factory=dict)


@dataclass(frozen=True)
class HoleInfo:
    """A solver-supplied answer definition (``def answer : Nat := ...``)."""

    name: str
    kind: str
    literal: bool
    value: str | None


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
            "replayed": rec.replayed if rec is not None else None,
            "holes": (
                {h.name: {"kind": h.kind, "literal": h.literal, "value": h.value} for h in rec.holes.values()}
                if rec is not None
                else {}
            ),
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

    candidate_axioms = (
        _require_str_list(data, "candidate_axioms") if "candidate_axioms" in data else frozenset()
    )

    type_repr = data.get("type_repr")
    if type_repr is not None and not isinstance(type_repr, str):
        raise ValueError("audit JSON field 'type_repr' must be a string")

    replayed = data.get("replayed")
    if replayed is not None and (type(replayed) is not int or replayed < 0):
        raise ValueError("audit JSON field 'replayed' must be a non-negative integer")

    return DeclAuditRecord(
        name=name,
        type=type_str,
        axioms=axioms,
        direct_deps=direct_deps,
        contains_sorry=contains_sorry,
        kind=kind_raw,
        candidate_axioms=candidate_axioms,
        type_repr=type_repr,
        replayed=replayed,
        closure=_parse_closure(data.get("closure")),
        holes=_parse_holes(data.get("holes")),
    )


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _parse_closure(raw: Any) -> dict[str, str] | None:
    """Map each statement-closure constant to the canonical JSON of its entry."""
    if raw is None:
        return None
    if not isinstance(raw, list):
        raise ValueError("audit JSON field 'closure' must be a list")
    out: dict[str, str] = {}
    for item in raw:
        if not isinstance(item, Mapping) or not isinstance(item.get("name"), str):
            raise ValueError("closure items must be objects with a string 'name'")
        if not isinstance(item.get("entry"), Mapping):
            raise ValueError(f"closure item {item.get('name')!r} lacks an 'entry' object")
        if item["name"] in out:
            raise ValueError(f"duplicate closure constant {item['name']!r}")
        out[item["name"]] = _canonical_json(item["entry"])
    return out


def _parse_holes(raw: Any) -> dict[str, HoleInfo]:
    if raw is None:
        return {}
    if not isinstance(raw, list):
        raise ValueError("audit JSON field 'holes' must be a list")
    out: dict[str, HoleInfo] = {}
    for item in raw:
        if not isinstance(item, Mapping):
            raise ValueError("hole items must be objects")
        name, kind, literal, value = (item.get(k) for k in ("name", "kind", "literal", "value"))
        if not isinstance(name, str) or not isinstance(kind, str) or type(literal) is not bool:
            raise ValueError("hole items need string 'name', string 'kind', boolean 'literal'")
        if value is not None and not isinstance(value, str):
            raise ValueError(f"hole {name!r} has a non-string 'value'")
        out[name] = HoleInfo(name=name, kind=kind, literal=literal, value=value)
    return out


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
    # An axiom declared by the candidate is never "standard", whatever its name.
    disallowed = (record.axioms - allowed_set) | record.candidate_axioms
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
    if record.candidate_axioms:
        own = ", ".join(sorted(record.candidate_axioms))
        reasons.append(f"axioms declared by the candidate itself, not the Lean toolchain: {own}")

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
    module: str,
    decl_name: str,
    *,
    nonce: str | None = None,
    search_paths: Iterable[str | Path] = (),
    trusted_paths: Iterable[str | Path] = (),
    holes: Iterable[str] = (),
    closure: bool = False,
    require_untrusted: bool = False,
    audit_script: Path | None = None,
    lean_bin: str | None = None,
) -> list[str]:
    """Build the argv that audits an already-compiled module with ``AuditDecl.lean``.

    The command runs ``lean`` directly, never ``lake env``: lake elaborates the
    workspace's lakefile, which a candidate's compile step could have rewritten.
    Use :func:`resolve_lean_environment` (before compiling) for the environment.
    Options are passed as ``key=value`` tokens because the ``lean`` executable
    intercepts ``--``-prefixed arguments that follow the script.
    """
    if not module:
        raise ValueError("module must be non-empty")
    if not decl_name:
        raise ValueError("decl_name must be non-empty")

    script = Path(audit_script) if audit_script is not None else default_audit_script()
    lean_exe = lean_bin or os.environ.get("OPEN_MATH_KIT_LEAN", "lean")
    cmd = [lean_exe, "--run", str(script), "module", str(module), decl_name]
    if nonce is not None:
        cmd.append(f"nonce={nonce}")
    cmd += [f"path={p}" for p in search_paths]
    cmd += [f"trusted-path={p}" for p in trusted_paths]
    cmd += [f"hole={h}" for h in holes]
    if closure:
        cmd.append("closure")
    if require_untrusted:
        cmd.append("require-untrusted")
    return cmd


def run_in_process_group(cmd: Sequence[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
    """``subprocess.run`` in a new session, killing the whole process group afterwards.

    The compile step runs candidate code, which could leave a background process
    behind to interfere with the audit that follows (for example by reading its
    argv). Killing the group removes such stragglers. A process that starts its
    own session escapes this; sandboxing the compile step is the real fix.
    """
    timeout = kwargs.pop("timeout", None)
    check = kwargs.pop("check", False)
    if kwargs.pop("capture_output", False):
        kwargs["stdout"] = subprocess.PIPE
        kwargs["stderr"] = subprocess.PIPE
    proc = subprocess.Popen(list(cmd), start_new_session=True, **kwargs)
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        _kill_group(proc.pid)
        proc.communicate()
        raise
    finally:
        _kill_group(proc.pid)
    result = subprocess.CompletedProcess(list(cmd), proc.returncode, out, err)
    if check:
        result.check_returncode()
    return result


def _kill_group(pgid: int) -> None:
    try:
        os.killpg(pgid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


# Variables the audit process keeps from the captured environment. Everything else is
# dropped: `LEAN_PATH` (the audit's own `import Lean` would be resolved through it, before
# the toolchain, from directories the compile step can write) and shared-library search
# paths such as `LD_LIBRARY_PATH` in particular. Project directories from `LEAN_PATH` are
# passed to the auditor as `path=` options instead, which it searches after the toolchain.
_AUDIT_ENV_KEEP = frozenset({"HOME", "USER", "LOGNAME", "LANG", "TMPDIR", "TERM"})
_AUDIT_ENV_KEEP_PREFIXES = ("LC_", "ELAN")


def _audit_environment(captured: Mapping[str, str], lean: str) -> dict[str, str]:
    kept = {
        k: v for k, v in captured.items()
        if k in _AUDIT_ENV_KEEP or k.startswith(_AUDIT_ENV_KEEP_PREFIXES)
    }
    # The toolchain's directory and the system default only: the project's PATH entries
    # (such as its build directory) are writable by the compile step.
    kept["PATH"] = os.pathsep.join(
        p for p in (str(Path(lean).parent) if os.sep in lean else "", os.defpath) if p
    )
    # A Lean panic continues with a default value; the auditor must stop instead.
    kept["LEAN_ABORT_ON_PANIC"] = "1"
    return kept


class LeanEnvironmentError(RuntimeError):
    """The Lean executable or its environment could not be determined."""


@dataclass(frozen=True)
class LeanEnvironment:
    """The ``lean`` executable and process environment for compiling and auditing."""

    lean: str
    env: Mapping[str, str]


_ENV_DUMP = "import json, os; print(json.dumps(dict(os.environ)))"


def resolve_lean_environment(
    *,
    project_root: Path | None = None,
    lake_bin: str | None = None,
    lean_bin: str | None = None,
    use_lake_env: bool = True,
    env: Mapping[str, str] | None = None,
    timeout_sec: float = 120.0,
    runner: Callable[..., subprocess.CompletedProcess[str]] = run_in_process_group,
) -> LeanEnvironment:
    """Fix the ``lean`` executable and environment before any candidate code runs.

    With ``use_lake_env``, ``lake env`` is run once in ``project_root`` to capture
    the project's environment (``LEAN_PATH``, and ``LEAN``, the toolchain's own
    binary). Every later step runs that ``lean`` directly. Running ``lake`` after
    the compile step would elaborate a lakefile the candidate could have rewritten.
    """
    run_env: dict[str, str] = dict(env) if env is not None else dict(os.environ)
    if use_lake_env:
        lake_exe = lake_bin or os.environ.get("OPEN_MATH_KIT_LAKE", "lake")
        cmd = [lake_exe, "env", sys.executable, "-I", "-c", _ENV_DUMP]
        try:
            proc = runner(
                cmd,
                cwd=str(project_root) if project_root is not None else None,
                env=run_env,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise LeanEnvironmentError(f"`lake env` failed: {exc}") from exc
        lines = proc.stdout.strip().splitlines()
        try:
            dumped = json.loads(lines[-1]) if proc.returncode == 0 and lines else None
        except json.JSONDecodeError:
            dumped = None
        if not isinstance(dumped, dict) or not all(
            isinstance(k, str) and isinstance(v, str) for k, v in dumped.items()
        ):
            detail = (proc.stderr or proc.stdout).strip()[:300]
            raise LeanEnvironmentError(f"`lake env` did not report an environment: {detail}")
        run_env = dumped
    name = lean_bin or run_env.get("LEAN") or os.environ.get("OPEN_MATH_KIT_LEAN", "lean")
    found = shutil.which(name, path=run_env.get("PATH")) or shutil.which(name)
    # If it is not found here, keep the name: launching it then fails, which fails the audit.
    lean = str(Path(found).absolute()) if found else name
    # A version manager's `lean` (elan) picks a toolchain from `lean-toolchain` files in
    # the working directory and its parents, which candidate code can write. Ask it once,
    # now, for the toolchain it means, and run that toolchain's binary from here on.
    try:
        proc = runner(
            [lean, "--print-prefix"],
            cwd=str(project_root) if project_root is not None else None,
            env=run_env, capture_output=True, text=True, timeout=timeout_sec, check=False,
        )
        prefix = proc.stdout.strip().splitlines()[-1] if proc.returncode == 0 and proc.stdout.strip() else ""
    except (subprocess.TimeoutExpired, OSError):
        prefix = ""
    if prefix:
        pinned = Path(prefix) / "bin" / Path(lean).name
        if pinned.is_file():
            lean = str(pinned)
    return LeanEnvironment(lean, run_env)


@dataclass(frozen=True)
class CompileResult:
    """Outcome of compiling an untrusted Lean file into an ``.olean``."""

    ok: bool
    module: str
    build_dir: Path
    reason: str = "ok"
    returncode: int = 0
    stdout: str = ""
    stderr: str = ""


def compile_lean_module(
    source: str | Path,
    workdir: Path,
    *,
    module_name: str = "Candidate",
    project_root: Path | None = None,
    lake_bin: str | None = None,
    lean_bin: str | None = None,
    use_lake_env: bool = True,
    timeout_sec: float = 600.0,
    env: Mapping[str, str] | None = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = run_in_process_group,
    lean_env: LeanEnvironment | None = None,
) -> CompileResult:
    """Compile ``source`` to ``workdir/build/<module_name>.olean`` in its own process.

    This step runs the candidate's elaboration-time code. Nothing it prints is
    trusted; only the ``.olean`` it leaves behind is passed on, as data, to the
    kernel-replaying audit. Pass ``lean_env`` (from :func:`resolve_lean_environment`)
    to reuse an environment fixed earlier; otherwise it is resolved here.
    """
    src_dir = workdir / "src"
    build_dir = workdir / "build"
    src_dir.mkdir(parents=True, exist_ok=True)
    build_dir.mkdir(parents=True, exist_ok=True)
    src_file = src_dir / f"{module_name}.lean"
    shutil.copyfile(source, src_file)
    olean = build_dir / f"{module_name}.olean"

    def failed(reason: str, rc: int, out: str = "", err: str = "") -> CompileResult:
        return CompileResult(False, module_name, build_dir, reason, rc, out, err)

    if lean_env is None:
        try:
            lean_env = resolve_lean_environment(
                project_root=project_root, lake_bin=lake_bin, lean_bin=lean_bin,
                use_lake_env=use_lake_env, env=env, runner=runner,
            )
        except LeanEnvironmentError as exc:
            return failed(str(exc), 127)
    cmd = [lean_env.lean, "-o", str(olean), src_file.name]
    cwd = str(src_dir)

    try:
        proc = runner(
            cmd,
            cwd=cwd,
            env=dict(lean_env.env),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return failed(f"candidate compilation timed out after {timeout_sec}s", 124)
    except OSError as exc:
        return failed(f"failed to invoke Lean compiler: {exc}", 127)

    if proc.returncode != 0:
        errors = [ln for ln in (proc.stdout + "\n" + proc.stderr).splitlines() if "error" in ln]
        detail = errors[0] if errors else (proc.stderr or proc.stdout).strip()[:300]
        return failed(f"candidate failed to compile: {detail}", proc.returncode, proc.stdout, proc.stderr)
    if not olean.is_file():
        return failed("candidate compilation produced no .olean", 1, proc.stdout, proc.stderr)
    return CompileResult(True, module_name, build_dir, "ok", 0, proc.stdout, proc.stderr)


def _failed_result(
    reason: str, allowed: frozenset[str], rc: int, dt: float, out: str = "", err: str = ""
) -> DeclAuditResult:
    return DeclAuditResult(
        ok=False,
        record=None,
        allowed_axioms=allowed,
        disallowed_axioms=frozenset(),
        reasons=(reason,),
        stdout=out,
        stderr=err,
        returncode=rc,
        duration_sec=dt,
    )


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
    search_paths: Iterable[str | Path] = (),
    trusted_paths: Iterable[str | Path] = (),
    holes: Iterable[str] = (),
    closure: bool = False,
    module_name: str = "Candidate",
    audit_script: Path | None = None,
    lake_bin: str | None = None,
    lean_bin: str | None = None,
    use_lake_env: bool = True,
    timeout_sec: float = 600.0,
    env: Mapping[str, str] | None = None,
    nonce: str | None = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = run_in_process_group,
    lean_env: LeanEnvironment | None = None,
) -> DeclAuditResult:
    """Audit ``decl_name`` in a Lean file (``mode="file"``) or a built module (``mode="module"``).

    File mode compiles the file in one process and audits the resulting
    ``.olean`` in another, so candidate code never runs where the verdict is
    produced. Module mode audits a module already on the search path. In both
    modes every constant outside the toolchain and ``trusted_paths`` is
    re-checked by the kernel before anything is reported.
    """
    if mode not in {"file", "module"}:
        raise ValueError(f"mode must be 'file' or 'module', got {mode!r}")
    allowed_set = frozenset(allowed_axioms)
    holes = tuple(holes)
    search_paths = [str(p) for p in search_paths]
    run_nonce = nonce if nonce is not None else secrets.token_hex(16)
    t0 = time.monotonic()

    # Fixed before the candidate runs; no later step may run `lake`. When judging several
    # candidates, resolve it once with resolve_lean_environment and pass it as `lean_env`.
    if lean_env is None:
        try:
            lean_env = resolve_lean_environment(
                project_root=project_root, lake_bin=lake_bin, lean_bin=lean_bin,
                use_lake_env=use_lake_env, env=env, runner=runner,
            )
        except LeanEnvironmentError as exc:
            return _failed_result(str(exc), allowed_set, 127, time.monotonic() - t0)

    with tempfile.TemporaryDirectory(prefix="omk-audit-") as tmp:
        if mode == "file":
            comp = compile_lean_module(
                target,
                Path(tmp),
                module_name=module_name,
                timeout_sec=timeout_sec,
                runner=runner,
                lean_env=lean_env,
            )
            if not comp.ok:
                return _failed_result(
                    comp.reason, allowed_set, comp.returncode, time.monotonic() - t0,
                    comp.stdout, comp.stderr,
                )
            module = comp.module
            search_paths = [str(comp.build_dir), *search_paths]
        else:
            module = str(target)

        # The project's LEAN_PATH reaches the auditor as options, never as LEAN_PATH.
        project_dirs = [d for d in lean_env.env.get("LEAN_PATH", "").split(os.pathsep) if d]
        cmd = build_audit_decl_cmd(
            module,
            decl_name,
            nonce=run_nonce,
            search_paths=[*search_paths, *project_dirs],
            trusted_paths=[str(p) for p in trusted_paths],
            holes=holes,
            closure=closure,
            require_untrusted=(mode == "file"),
            audit_script=audit_script,
            lean_bin=lean_env.lean,
        )
        audit_env = _audit_environment(lean_env.env, lean_env.lean)
        audit_cwd = tmp if mode == "file" else (str(project_root) if project_root is not None else None)
        try:
            proc = runner(
                cmd,
                cwd=audit_cwd,
                env=audit_env,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return _failed_result(
                f"Lean declaration audit timed out after {timeout_sec}s",
                allowed_set, 124, time.monotonic() - t0,
            )
        except OSError as exc:
            return _failed_result(
                f"failed to invoke Lean auditor: {exc}", allowed_set, 127, time.monotonic() - t0
            )

    dt = time.monotonic() - t0
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip().splitlines()
        msg = f"Lean auditor exited with status {proc.returncode}"
        if detail:
            msg += f": {detail[0]}"
        return _failed_result(msg, allowed_set, proc.returncode, dt, proc.stdout, proc.stderr)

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


def compare_statement_closures(reference: Mapping[str, str], candidate: Mapping[str, str]) -> list[str]:
    """Differences between a trusted statement's closure and a proof's closure.

    Both map constant names to canonical JSON entries. Any missing, extra, or
    changed constant means the proof does not prove the trusted statement.
    """
    reasons: list[str] = []
    for name in sorted(reference.keys() - candidate.keys()):
        reasons.append(f"statement constant '{name}' is missing from the proof's statement")
    for name in sorted(candidate.keys() - reference.keys()):
        reasons.append(f"proof's statement depends on '{name}', which the trusted statement does not")
    for name in sorted(reference.keys() & candidate.keys()):
        if reference[name] != candidate[name]:
            reasons.append(f"statement constant '{name}' differs from the trusted statement")
    return reasons


@dataclass(frozen=True)
class ProofCheckResult:
    """Verdict for a candidate proof checked against a trusted statement file."""

    ok: bool
    decl: str
    reasons: tuple[str, ...]
    answers: Mapping[str, str]
    statement: DeclAuditResult
    proof: DeclAuditResult

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "decl": self.decl,
            "answers": dict(self.answers),
            "reasons": list(self.reasons),
            "proof": self.proof.to_dict(),
        }


def check_proof_against_statement(
    statement: str | Path,
    proof: str | Path,
    decl_name: str,
    *,
    holes: Iterable[str] = (),
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    require_theorem: bool = True,
    **audit_kwargs: Any,
) -> ProofCheckResult:
    """Check that ``proof`` proves exactly the ``decl_name`` stated in ``statement``.

    ``statement`` is trusted and may contain ``sorry``. ``proof`` is a copy of
    it with proofs (and hole values) filled in, plus any helper declarations.
    Both are compiled and kernel-replayed separately under the same module
    name. The proof passes only if it has no ``sorry`` and only allowed axioms,
    its target's type and statement closure equal the trusted ones, and every
    hole is a natural-number literal.
    """
    holes = tuple(holes)
    # One environment for both audits, fixed before the candidate is compiled.
    if audit_kwargs.get("lean_env") is None:
        try:
            audit_kwargs["lean_env"] = resolve_lean_environment(
                project_root=audit_kwargs.get("project_root"),
                lake_bin=audit_kwargs.get("lake_bin"),
                lean_bin=audit_kwargs.get("lean_bin"),
                use_lake_env=audit_kwargs.get("use_lake_env", True),
                env=audit_kwargs.get("env"),
                runner=audit_kwargs.get("runner", run_in_process_group),
            )
        except LeanEnvironmentError as exc:
            return ProofCheckResult(False, decl_name, (str(exc),), {}, None, None)
    stmt = audit_declaration(
        statement, decl_name, holes=holes, closure=True,
        allowed_axioms=allowed_axioms, **audit_kwargs,
    )
    cand = audit_declaration(
        proof, decl_name, holes=holes, closure=True,
        allowed_axioms=allowed_axioms, require_theorem=require_theorem, **audit_kwargs,
    )

    def result(reasons: list[str], answers: dict[str, str]) -> ProofCheckResult:
        return ProofCheckResult(not reasons, decl_name, tuple(reasons), answers, stmt, cand)

    if stmt.record is None or stmt.record.closure is None:
        return result([f"trusted statement could not be audited: {stmt.reason}"], {})

    reasons: list[str] = []
    for h in holes:
        info = stmt.record.holes.get(h)
        if info is None or info.kind != "def":
            reasons.append(f"trusted statement has no definition '{h}' to use as an answer hole")
        elif stmt.record.closure is not None and h not in stmt.record.closure:
            reasons.append(f"answer hole '{h}' is not used by the statement of '{decl_name}'")

    reasons.extend(cand.reasons)
    rec = cand.record
    if rec is None or rec.closure is None:
        return result(reasons or ["proof produced no audit record"], {})

    if rec.type_repr != stmt.record.type_repr:
        reasons.append(f"type of '{decl_name}' differs from the trusted statement")
    reasons.extend(compare_statement_closures(stmt.record.closure, rec.closure))

    answers: dict[str, str] = {}
    for h in holes:
        info = rec.holes.get(h)
        if info is None or not info.literal or info.value is None:
            kind = info.kind if info is not None else "missing"
            reasons.append(f"answer '{h}' must be a natural-number literal (found {kind} with a non-literal value)")
        else:
            answers[h] = info.value
    return result(reasons, answers)
