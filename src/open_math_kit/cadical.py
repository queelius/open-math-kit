"""Multi-seed CaDiCaL portfolio runner with immediate sibling cancellation.

Follows standard SAT competition / CaDiCaL exit codes:
- ``10`` -> ``SolveStatus.SAT`` (parses ``v ...`` model lines)
- ``20`` -> ``SolveStatus.UNSAT`` (supports optional LRAT proof output)
- ``0``  -> ``SolveStatus.UNKNOWN`` (timeout / resource limit)
"""

from __future__ import annotations

import os
import shutil
import subprocess
import threading
import time
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Mapping, Sequence

from open_math_kit.cnf import CNF, parse_dimacs_model


class SolveStatus(str, Enum):
    SAT = "SAT"
    UNSAT = "UNSAT"
    UNKNOWN = "UNKNOWN"
    ERROR = "ERROR"


@dataclass(frozen=True)
class SolveResult:
    """Structured outcome from a single CaDiCaL run or multi-seed portfolio."""

    status: SolveStatus
    model: Mapping[int, bool] = field(default_factory=dict)
    winning_seed: int | None = None
    returncode: int = 0
    duration_sec: float = 0.0
    lrat_path: Path | None = None
    stdout: str = ""
    stderr: str = ""
    error: str = ""


def find_cadical(explicit: str | Path | None = None) -> str:
    """Locate the ``cadical`` binary via explicit path, env var, or ``PATH``."""
    if explicit is not None:
        return str(explicit)
    env_bin = os.environ.get("OPEN_MATH_KIT_CADICAL") or os.environ.get("CADICAL_BIN")
    if env_bin:
        return env_bin
    found = shutil.which("cadical")
    if found:
        return found
    raise FileNotFoundError(
        "cadical binary not found; pass cadical_bin, set OPEN_MATH_KIT_CADICAL, "
        "or install cadical on PATH"
    )


def build_cadical_cmd(
    cnf_path: Path,
    *,
    cadical_bin: str,
    seed: int = 0,
    timeout_sec: int | None = None,
    lrat_path: Path | None = None,
    extra_args: Sequence[str] = (),
) -> list[str]:
    """Construct a safe CaDiCaL command vector (no shell, no unsupported flags)."""
    cmd = [cadical_bin, f"--seed={seed}"]
    if timeout_sec is not None and timeout_sec > 0:
        cmd.append(f"-t")
        cmd.append(str(int(timeout_sec)))
    if lrat_path is not None:
        cmd.extend(["--unsat", "--lrat=true", "--binary=false"])
    cmd.extend(extra_args)
    cmd.append(str(cnf_path))
    if lrat_path is not None:
        cmd.append(str(lrat_path))
    return cmd


class CadicalPortfolio:
    """Run multiple CaDiCaL seeds concurrently and stop siblings on first result."""

    def __init__(
        self,
        cadical_bin: str | Path | None = None,
        *,
        seeds: Sequence[int] = (1, 2, 3, 4),
        extra_args: Sequence[str] = (),
    ) -> None:
        self._explicit_bin = cadical_bin
        self.seeds = tuple(seeds) if seeds else (1,)
        self.extra_args = tuple(extra_args)

    def _resolve_bin(self) -> str:
        return find_cadical(self._explicit_bin)

    def solve_file(
        self,
        cnf_path: Path,
        *,
        timeout_sec: float | None = None,
        lrat_dir: Path | None = None,
        extra_args: Sequence[str] = (),
    ) -> SolveResult:
        """Solve a DIMACS CNF file with the configured seed portfolio."""
        cadical_bin = self._resolve_bin()
        cnf_file = Path(cnf_path)
        all_extra = self.extra_args + tuple(extra_args)
        t0 = time.monotonic()

        if lrat_dir is not None:
            Path(lrat_dir).mkdir(parents=True, exist_ok=True)

        procs: list[tuple[int, subprocess.Popen[str], Path | None]] = []
        winner_lock = threading.Lock()
        winner_event = threading.Event()
        winner: list[SolveResult] = []
        fallback_results: list[SolveResult] = []

        def terminate_others(except_pid: int | None = None) -> None:
            for _, p, _ in procs:
                if except_pid is not None and p.pid == except_pid:
                    continue
                if p.poll() is None:
                    try:
                        p.terminate()
                    except OSError:
                        pass

        def wait_worker(seed: int, proc: subprocess.Popen[str], lrat_p: Path | None) -> None:
            try:
                stdout, stderr = proc.communicate(timeout=timeout_sec)
            except subprocess.TimeoutExpired:
                proc.kill()
                stdout, stderr = proc.communicate()
                with winner_lock:
                    fallback_results.append(
                        SolveResult(
                            status=SolveStatus.UNKNOWN,
                            winning_seed=seed,
                            returncode=0,
                            duration_sec=time.monotonic() - t0,
                            stdout=stdout,
                            stderr=stderr,
                            error="timeout",
                        )
                    )
                return

            rc = proc.returncode
            dt = time.monotonic() - t0
            if rc == 10:
                res = SolveResult(
                    status=SolveStatus.SAT,
                    model=parse_dimacs_model(stdout),
                    winning_seed=seed,
                    returncode=rc,
                    duration_sec=dt,
                    stdout=stdout,
                    stderr=stderr,
                )
                with winner_lock:
                    if not winner:
                        winner.append(res)
                        winner_event.set()
                        terminate_others(except_pid=proc.pid)
            elif rc == 20:
                res = SolveResult(
                    status=SolveStatus.UNSAT,
                    winning_seed=seed,
                    returncode=rc,
                    duration_sec=dt,
                    lrat_path=lrat_p,
                    stdout=stdout,
                    stderr=stderr,
                )
                with winner_lock:
                    if not winner:
                        winner.append(res)
                        winner_event.set()
                        terminate_others(except_pid=proc.pid)
            elif rc == 0:
                with winner_lock:
                    fallback_results.append(
                        SolveResult(
                            status=SolveStatus.UNKNOWN,
                            winning_seed=seed,
                            returncode=rc,
                            duration_sec=dt,
                            stdout=stdout,
                            stderr=stderr,
                        )
                    )
            else:
                with winner_lock:
                    fallback_results.append(
                        SolveResult(
                            status=SolveStatus.ERROR,
                            winning_seed=seed,
                            returncode=rc,
                            duration_sec=dt,
                            stdout=stdout,
                            stderr=stderr,
                            error=f"cadical exited with code {rc}",
                        )
                    )

        try:
            for seed in self.seeds:
                lrat_p = (
                    Path(lrat_dir) / f"{cnf_file.stem}.seed{seed}.lrat"
                    if lrat_dir is not None
                    else None
                )
                cmd = build_cadical_cmd(
                    cnf_file,
                    cadical_bin=cadical_bin,
                    seed=seed,
                    timeout_sec=int(timeout_sec) if timeout_sec else None,
                    lrat_path=lrat_p,
                    extra_args=all_extra,
                )
                proc = subprocess.Popen(
                    cmd,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                procs.append((seed, proc, lrat_p))

            threads = [
                threading.Thread(
                    target=wait_worker, args=(seed, proc, lrat_p), daemon=True
                )
                for seed, proc, lrat_p in procs
            ]
            for th in threads:
                th.start()
            for th in threads:
                th.join()
        finally:
            terminate_others()
            for _, proc, _ in procs:
                if proc.poll() is None:
                    try:
                        proc.kill()
                        proc.wait(timeout=2)
                    except OSError:
                        pass

        if winner:
            return winner[0]
        if fallback_results:
            # Prefer UNKNOWN over ERROR only if all non-error seeds simply timed out
            unknowns = [r for r in fallback_results if r.status == SolveStatus.UNKNOWN]
            if unknowns:
                return unknowns[0]
            return fallback_results[0]
        return SolveResult(
            status=SolveStatus.ERROR,
            duration_sec=time.monotonic() - t0,
            error="no portfolio workers ran",
        )

    def solve_cnf(
        self,
        cnf: CNF,
        work_dir: Path,
        *,
        name: str = "formula.cnf",
        timeout_sec: float | None = None,
        lrat_dir: Path | None = None,
        extra_args: Sequence[str] = (),
    ) -> SolveResult:
        """Write ``cnf`` to ``work_dir / name`` and solve with the portfolio."""
        cnf_path = cnf.write_dimacs(Path(work_dir) / name)
        return self.solve_file(
            cnf_path,
            timeout_sec=timeout_sec,
            lrat_dir=lrat_dir,
            extra_args=extra_args,
        )
