"""Tests for DIMACS CNF builder and multi-seed CaDiCaL portfolio runner."""

from __future__ import annotations

import stat
import sys
from pathlib import Path

from open_math_kit.cadical import CadicalPortfolio, SolveStatus, build_cadical_cmd
from open_math_kit.cnf import CNF, parse_dimacs_model, verify_model


def test_cnf_gates_cardinality_and_model_verification() -> None:
    cnf = CNF()
    cnf.add_comment("Gate and Sinz AMO test")
    a = cnf.new_var("a")
    b = cnf.new_var("b")
    c_and = cnf.new_var("and")
    c_or = cnf.new_var("or")
    c_xor = cnf.new_var("xor")

    cnf.add_and_gate(c_and, a, b)
    cnf.add_or_gate(c_or, a, b)
    cnf.add_xor2(c_xor, a, b)
    cnf.add_clause((a, -a))  # tautology dropped

    xs = [cnf.new_var(f"x{i}") for i in range(6)]
    cnf.add_exactly_one(xs, use_sinz=True)

    dimacs = cnf.to_dimacs()
    assert dimacs.startswith("c Gate and Sinz AMO test\np cnf ")

    # Valid model: a=True, b=False => and=False, or=True, xor=True, x2=True (all other xs=False)
    # Auxiliary Sinz vars s0..s4: s0=False, s1=False, s2=True, s3=True, s4=True
    model = {
        a: True,
        b: False,
        c_and: False,
        c_or: True,
        c_xor: True,
        xs[0]: False,
        xs[1]: False,
        xs[2]: True,
        xs[3]: False,
        xs[4]: False,
        xs[5]: False,
        xs[-1] + 1: False,
        xs[-1] + 2: False,
        xs[-1] + 3: True,
        xs[-1] + 4: True,
        xs[-1] + 5: True,
    }
    assert verify_model(cnf, model)

    # Flipping another x to True violates Sinz AMO
    bad_model = dict(model)
    bad_model[xs[4]] = True
    assert not verify_model(cnf, bad_model)


def test_parse_dimacs_model() -> None:
    out = "s SATISFIABLE\nv 1 -2 3 0\nv -4 5 0\n"
    assert parse_dimacs_model(out) == {1: True, 2: False, 3: True, 4: False, 5: True}


def test_build_cadical_cmd_lrat_flags(tmp_path: Path) -> None:
    cmd = build_cadical_cmd(
        tmp_path / "f.cnf",
        cadical_bin="cadical",
        seed=7,
        timeout_sec=30,
        lrat_path=tmp_path / "f.lrat",
    )
    assert cmd[:4] == ["cadical", "--seed=7", "-t", "30"]
    assert "--unsat" in cmd
    assert "--lrat=true" in cmd
    assert "--binary=false" in cmd
    assert cmd[-2:] == [str(tmp_path / "f.cnf"), str(tmp_path / "f.lrat")]


def _write_fake_cadical(path: Path, body: str) -> Path:
    script = f"#!{sys.executable}\n{body}\n"
    path.write_text(script, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IEXEC)
    return path


def test_portfolio_sat_winner_cancels_slow_siblings(tmp_path: Path) -> None:
    # Seed 2 returns SAT immediately; other seeds sleep 5s and should be terminated
    fake = _write_fake_cadical(
        tmp_path / "fake_cadical.py",
        """
import sys, time
seed = 0
for arg in sys.argv[1:]:
    if arg.startswith("--seed="):
        seed = int(arg.split("=")[1])
if seed == 2:
    print("s SATISFIABLE")
    print("v 1 -2 0")
    sys.exit(10)
time.sleep(5)
sys.exit(0)
""",
    )
    cnf = CNF()
    x, y = cnf.new_var(), cnf.new_var()
    cnf.add_unit(x)
    cnf.add_unit(-y)

    portfolio = CadicalPortfolio(fake, seeds=(1, 2, 3))
    res = portfolio.solve_cnf(cnf, tmp_path, timeout_sec=10)
    assert res.status == SolveStatus.SAT
    assert res.winning_seed == 2
    assert res.model == {1: True, 2: False}
    assert verify_model(cnf, res.model)
    assert res.duration_sec < 3.0


def test_portfolio_unsat_and_lrat(tmp_path: Path) -> None:
    fake = _write_fake_cadical(
        tmp_path / "fake_unsat.py",
        """
import pathlib, sys
lrat = pathlib.Path(sys.argv[-1])
lrat.write_text("1 0\\n", encoding="utf-8")
print("s UNSATISFIABLE")
sys.exit(20)
""",
    )
    cnf = CNF()
    x = cnf.new_var()
    cnf.add_unit(x)
    cnf.add_unit(-x)

    portfolio = CadicalPortfolio(fake, seeds=(11, 22))
    res = portfolio.solve_cnf(cnf, tmp_path, lrat_dir=tmp_path / "lrat")
    assert res.status == SolveStatus.UNSAT
    assert res.lrat_path is not None
    assert res.lrat_path.is_file()
