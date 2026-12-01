"""Integration test for the C++20 LowerBin subcube-DAG certificate engine."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest


@pytest.mark.skipif(shutil.which("g++") is None, reason="g++ not installed")
def test_exact_dag_compiles_and_emits_valid_json_certificate(tmp_path: Path) -> None:
    repo_root = Path(__file__).resolve().parent.parent
    src = repo_root / "engines" / "exact_dag.cpp"
    exe = tmp_path / "exact_dag"
    cert = tmp_path / "parity3.json"

    compile_proc = subprocess.run(
        ["g++", "-O3", "-std=c++20", "-Wall", "-Wextra", "-Werror", "-o", str(exe), str(src)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert compile_proc.returncode == 0, compile_proc.stderr

    run_proc = subprocess.run(
        [str(exe), "3", "0x96", "--json-out", str(cert)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert run_proc.returncode == 0, run_proc.stderr
    assert "RESULT PROVED lb=6" in run_proc.stdout
    data = json.loads(cert.read_text(encoding="utf-8"))
    assert data["n"] == 3
    assert data["lb"] == 6
    assert data["exact"] is True
    assert len(data["subcubes"]) >= 1
