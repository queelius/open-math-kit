"""Sound Lean 4 axiom parsing, subset checking, and quote-safe batch verification.

Key invariants enforced here:
- **Subset semantics**: a theorem is sound when its axioms are a *subset* of the
  allowed axioms (default: ``{"propext", "Classical.choice", "Quot.sound"}``).
  Both 0-axiom proofs (``does not depend on any axioms``) and strict-subset
  proofs (e.g., ``[propext]`` only) pass cleanly.
- **No shell / xargs interpolation**: all external invocations use Python
  ``subprocess.run`` with argument lists, so filenames containing spaces,
  apostrophes, or quotes cannot crash or inject shell syntax.
- **No silent partial success**: batch verification tracks every requested
  target by its normalized relative key (avoiding basename collisions) and
  never reports overall success if any target fails, times out, or produces
  missing output.
- **Kernel-level replay option**: includes helpers for running ``lean4checker``
  on compiled ``.olean`` files when reviewing untrusted pull requests.
"""

from __future__ import annotations

import os
import re
import shlex
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Iterable, Mapping, Sequence

STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_DEPENDS_RE = re.compile(
    r"^'(?P<name>[^']+)'\s+depends on axioms:\s*\[(?P<axioms>[^\]]*)\]\s*$"
)
_NO_AXIOMS_RE = re.compile(
    r"^'(?P<name>[^']+)'\s+does not depend on any axioms\s*$"
)


@dataclass(frozen=True)
class AxiomCheckResult:
    """Result of checking parsed `#print axioms` output for a single theorem."""

    theorem: str
    found: bool
    axioms: frozenset[str]
    allowed: frozenset[str]
    disallowed: frozenset[str]
    ok: bool
    reason: str = ""


@dataclass(frozen=True)
class FileVerificationResult:
    """Verification outcome for one Lean 4 file, keyed by relative path."""

    key: str
    path: Path
    ok: bool
    returncode: int
    duration_sec: float
    axiom_results: tuple[AxiomCheckResult, ...] = ()
    stdout: str = ""
    stderr: str = ""
    error: str = ""


@dataclass(frozen=True)
class BatchVerificationReport:
    """Aggregate report for batch Lean verification with strict accounting."""

    expected_keys: tuple[str, ...]
    results: Mapping[str, FileVerificationResult] = field(default_factory=dict)

    @property
    def missing_keys(self) -> tuple[str, ...]:
        return tuple(k for k in self.expected_keys if k not in self.results)

    @property
    def failed_keys(self) -> tuple[str, ...]:
        return tuple(
            k for k in self.expected_keys if k in self.results and not self.results[k].ok
        )

    @property
    def passed_count(self) -> int:
        return sum(
            1 for k in self.expected_keys if k in self.results and self.results[k].ok
        )

    @property
    def all_ok(self) -> bool:
        return (
            len(self.expected_keys) > 0
            and len(self.missing_keys) == 0
            and len(self.failed_keys) == 0
        )

    @property
    def exit_code(self) -> int:
        return 0 if self.all_ok else 1


def parse_print_axioms(output: str) -> dict[str, frozenset[str]]:
    """Parse Lean 4 ``#print axioms`` output into ``{theorem_name: frozenset(axioms)}``.

    Handles both:
    - ``'Foo.bar' does not depend on any axioms`` -> ``frozenset()``
    - ``'Foo.bar' depends on axioms: [propext, Classical.choice]`` -> ``frozenset({...})``
    - ``'Foo.bar' depends on axioms: []`` -> ``frozenset()``
    """
    parsed: dict[str, frozenset[str]] = {}
    for raw_line in output.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = _NO_AXIOMS_RE.match(line)
        if m_none:
            parsed[m_none.group("name")] = frozenset()
            continue
        m_dep = _DEPENDS_RE.match(line)
        if m_dep:
            raw_list = m_dep.group("axioms").strip()
            if not raw_list:
                axioms: frozenset[str] = frozenset()
            else:
                axioms = frozenset(
                    item.strip() for item in raw_list.split(",") if item.strip()
                )
            parsed[m_dep.group("name")] = axioms
    return parsed


def check_axiom_set(
    output: str,
    theorem: str | None = None,
    allowed: Iterable[str] = STANDARD_AXIOMS,
) -> AxiomCheckResult:
    """Verify that the axioms reported by ``#print axioms`` are a subset of ``allowed``.

    If ``theorem`` is ``None``, requires exactly one theorem report in ``output``.
    If ``theorem`` is provided, checks that specific theorem entry and fails if
    missing.
    """
    allowed_set = frozenset(allowed)
    parsed = parse_print_axioms(output)

    if theorem is None:
        if len(parsed) == 0:
            return AxiomCheckResult(
                theorem="<unknown>",
                found=False,
                axioms=frozenset(),
                allowed=allowed_set,
                disallowed=frozenset(),
                ok=False,
                reason="no '#print axioms' output found",
            )
        if len(parsed) > 1:
            names = ", ".join(sorted(parsed))
            return AxiomCheckResult(
                theorem="<ambiguous>",
                found=False,
                axioms=frozenset(),
                allowed=allowed_set,
                disallowed=frozenset(),
                ok=False,
                reason=f"expected 1 theorem in output, found {len(parsed)}: {names}",
            )
        (theorem, axioms) = next(iter(parsed.items()))
    else:
        if theorem not in parsed:
            return AxiomCheckResult(
                theorem=theorem,
                found=False,
                axioms=frozenset(),
                allowed=allowed_set,
                disallowed=frozenset(),
                ok=False,
                reason=f"theorem '{theorem}' missing from '#print axioms' output",
            )
        axioms = parsed[theorem]

    disallowed = axioms - allowed_set
    if disallowed:
        bad = ", ".join(sorted(disallowed))
        return AxiomCheckResult(
            theorem=theorem,
            found=True,
            axioms=axioms,
            allowed=allowed_set,
            disallowed=disallowed,
            ok=False,
            reason=f"disallowed axioms: {bad}",
        )

    return AxiomCheckResult(
        theorem=theorem,
        found=True,
        axioms=axioms,
        allowed=allowed_set,
        disallowed=frozenset(),
        ok=True,
        reason="ok",
    )


def _canonical_key(path: Path, project_root: Path | None) -> str:
    """Compute a collision-free POSIX key for a file path."""
    resolved = path.resolve()
    if project_root is not None:
        try:
            return resolved.relative_to(project_root.resolve()).as_posix()
        except ValueError:
            pass
    return resolved.as_posix()


def build_lean4checker_cmd(
    module: str,
    *,
    lake_bin: str = "lake",
    fresh: bool = True,
) -> list[str]:
    """Build a safe command vector for kernel-level `.olean` replay via ``lean4checker``.

    For untrusted PRs, text-based scanning and even `#print axioms` inside a
    modified environment are insufficient if the PR can execute custom
    elaborators or corrupt `.olean` artifacts. Running ``lean4checker --fresh``
    replays the compiled environment directly in the Lean 4 kernel.
    """
    cmd = [lake_bin, "exe", "lean4checker"]
    if fresh:
        cmd.append("--fresh")
    cmd.append(module)
    return cmd


def verify_olean_with_lean4checker(
    module: str,
    *,
    project_root: Path,
    lake_bin: str = "lake",
    fresh: bool = True,
    timeout_sec: float = 600.0,
    env: Mapping[str, str] | None = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> FileVerificationResult:
    """Verify a compiled Lean 4 module's `.olean` via ``lean4checker``."""
    cmd = build_lean4checker_cmd(module, lake_bin=lake_bin, fresh=fresh)
    t0 = time.monotonic()
    try:
        proc = runner(
            cmd,
            cwd=str(project_root),
            env=dict(env) if env is not None else None,
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        return FileVerificationResult(
            key=module,
            path=project_root / module,
            ok=False,
            returncode=124,
            duration_sec=time.monotonic() - t0,
            error=f"lean4checker timed out after {timeout_sec}s: {exc}",
        )
    except OSError as exc:
        return FileVerificationResult(
            key=module,
            path=project_root / module,
            ok=False,
            returncode=127,
            duration_sec=time.monotonic() - t0,
            error=f"failed to invoke {shlex.join(cmd)}: {exc}",
        )

    dt = time.monotonic() - t0
    ok = proc.returncode == 0
    return FileVerificationResult(
        key=module,
        path=project_root / module,
        ok=ok,
        returncode=proc.returncode,
        duration_sec=dt,
        stdout=proc.stdout,
        stderr=proc.stderr,
        error="" if ok else f"lean4checker exited with code {proc.returncode}",
    )


def verify_lean_file(
    lean_file: Path,
    *,
    project_root: Path | None = None,
    expected_theorems: Sequence[str] | None = None,
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    lake_bin: str | None = None,
    lean_bin: str | None = None,
    use_lake_env: bool = True,
    timeout_sec: float = 600.0,
    env: Mapping[str, str] | None = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> FileVerificationResult:
    """Compile and check one Lean 4 file without shell interpolation.

    If ``expected_theorems`` is given, every listed theorem must appear in
    ``#print axioms`` output with axioms a subset of ``allowed_axioms``.
    If ``expected_theorems`` is ``None`` and ``#print axioms`` lines are present
    in stdout, every reported theorem is checked against ``allowed_axioms``.
    """
    path = Path(lean_file)
    key = _canonical_key(path, project_root)
    lake_exe = lake_bin or os.environ.get("OPEN_MATH_KIT_LAKE", "lake")
    lean_exe = lean_bin or os.environ.get("OPEN_MATH_KIT_LEAN", "lean")

    if use_lake_env:
        cmd = [lake_exe, "env", lean_exe, str(path)]
    else:
        cmd = [lean_exe, str(path)]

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
        return FileVerificationResult(
            key=key,
            path=path,
            ok=False,
            returncode=124,
            duration_sec=time.monotonic() - t0,
            error=f"timed out after {timeout_sec}s",
        )
    except OSError as exc:
        return FileVerificationResult(
            key=key,
            path=path,
            ok=False,
            returncode=127,
            duration_sec=time.monotonic() - t0,
            error=f"failed to execute Lean: {exc}",
        )

    dt = time.monotonic() - t0
    combined_out = proc.stdout + ("\n" + proc.stderr if proc.stderr else "")
    axiom_results: list[AxiomCheckResult] = []
    error = ""

    if proc.returncode != 0:
        error = f"Lean exited with status {proc.returncode}"
        return FileVerificationResult(
            key=key,
            path=path,
            ok=False,
            returncode=proc.returncode,
            duration_sec=dt,
            stdout=proc.stdout,
            stderr=proc.stderr,
            error=error,
        )

    if expected_theorems is not None:
        for thm in expected_theorems:
            res = check_axiom_set(combined_out, theorem=thm, allowed=allowed_axioms)
            axiom_results.append(res)
    else:
        parsed = parse_print_axioms(combined_out)
        for thm in sorted(parsed):
            res = check_axiom_set(combined_out, theorem=thm, allowed=allowed_axioms)
            axiom_results.append(res)

    failed_ax = [r for r in axiom_results if not r.ok]
    if failed_ax:
        error = "; ".join(f"{r.theorem}: {r.reason}" for r in failed_ax)
        return FileVerificationResult(
            key=key,
            path=path,
            ok=False,
            returncode=1,
            duration_sec=dt,
            axiom_results=tuple(axiom_results),
            stdout=proc.stdout,
            stderr=proc.stderr,
            error=error,
        )

    return FileVerificationResult(
        key=key,
        path=path,
        ok=True,
        returncode=0,
        duration_sec=dt,
        axiom_results=tuple(axiom_results),
        stdout=proc.stdout,
        stderr=proc.stderr,
    )


def verify_lean_batch(
    files: Sequence[Path],
    *,
    project_root: Path | None = None,
    expected_theorems_by_key: Mapping[str, Sequence[str]] | None = None,
    allowed_axioms: Iterable[str] = STANDARD_AXIOMS,
    max_workers: int = 4,
    lake_bin: str | None = None,
    lean_bin: str | None = None,
    use_lake_env: bool = True,
    timeout_sec: float = 600.0,
    env: Mapping[str, str] | None = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> BatchVerificationReport:
    """Verify a batch of Lean 4 files concurrently with strict key accounting.

    - Keys every file by its relative path from ``project_root`` (or full POSIX
      path) so files sharing a basename in different subdirectories never
      collide.
    - Uses ``subprocess.run`` list arguments (no ``xargs``, no shell quoting).
    - Fails closed if any file errors, times out, fails axiom checks, or is
      duplicate/missing.
    """
    if not files:
        return BatchVerificationReport(expected_keys=(), results={})

    file_pairs: list[tuple[str, Path]] = []
    seen: set[str] = set()
    for f in files:
        p = Path(f)
        k = _canonical_key(p, project_root)
        if k in seen:
            raise ValueError(f"Duplicate target key in batch: {k}")
        seen.add(k)
        file_pairs.append((k, p))

    expected_keys = tuple(k for k, _ in file_pairs)
    results: dict[str, FileVerificationResult] = {}

    workers = max(1, min(max_workers, len(file_pairs)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        future_map = {}
        for key, path in file_pairs:
            exp_thms = (
                expected_theorems_by_key.get(key)
                if expected_theorems_by_key is not None
                else None
            )
            fut = pool.submit(
                verify_lean_file,
                path,
                project_root=project_root,
                expected_theorems=exp_thms,
                allowed_axioms=allowed_axioms,
                lake_bin=lake_bin,
                lean_bin=lean_bin,
                use_lake_env=use_lake_env,
                timeout_sec=timeout_sec,
                env=env,
                runner=runner,
            )
            future_map[fut] = (key, path)

        for fut in as_completed(future_map):
            key, path = future_map[fut]
            try:
                res = fut.result()
                results[key] = res
            except Exception as exc:  # pragma: no cover - defensive fallback
                results[key] = FileVerificationResult(
                    key=key,
                    path=path,
                    ok=False,
                    returncode=1,
                    duration_sec=0.0,
                    error=f"unexpected verifier exception: {exc}",
                )

    return BatchVerificationReport(expected_keys=expected_keys, results=results)
