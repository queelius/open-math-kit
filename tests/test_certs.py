"""Tests for standalone pure-kernel Lean 4 certificate engines."""

from __future__ import annotations

import json
from pathlib import Path

from open_math_kit.certs import (
    render_3col_unsat_lean,
    render_disjoint_walks_no_lean,
    render_disjoint_walks_yes_lean,
    solve_3col_unsat,
    solve_disjoint_walks_no,
    solve_disjoint_walks_yes,
)
from open_math_kit.cli import main as cli_main
from open_math_kit.hygiene import STRICT_PRESET, check_lean_source


def test_3col_unsat_k4_and_bipartite(tmp_path: Path) -> None:
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    cert = solve_3col_unsat(k4)
    assert cert is not None
    assert cert.nodes <= 5
    lean = render_3col_unsat_lean("k4_not_3col", k4, cert)
    assert "import Mathlib" in lean
    assert "native_decide" not in lean
    assert "sorry" not in lean
    assert check_lean_source(lean, policy=STRICT_PRESET).ok

    # Triangle is 3-colorable -> None
    c3 = [(0, 1), (1, 2), (2, 0)]
    assert solve_3col_unsat(c3) is None

    # CLI round-trip
    in_json = tmp_path / "k4.json"
    out_lean = tmp_path / "K4.lean"
    in_json.write_text(json.dumps({"edges": k4, "n": 4}), encoding="utf-8")
    assert cli_main(["prove-3col", str(in_json), "--theorem", "k4_thm", "-o", str(out_lean)]) == 0
    assert "theorem k4_thm" in out_lean.read_text(encoding="utf-8")


def test_disjoint_walks_yes_and_no(tmp_path: Path) -> None:
    # Two disjoint 2-cycles: 0 <-> 1 and 2 <-> 3
    adj_yes = [[1], [0], [3], [2]]
    yes = solve_disjoint_walks_yes(adj_yes, 0, 2)
    assert yes is not None
    assert set(yes.lp + yes.cp).isdisjoint(set(yes.lq + yes.cq))
    lean_yes = render_disjoint_walks_yes_lean("two_cycles_yes", adj_yes, 0, 2, yes)
    assert "import Mathlib" in lean_yes
    assert check_lean_source(lean_yes, policy=STRICT_PRESET).ok

    # Shared bottleneck vertex 2: 0 -> 2, 1 -> 2, 2 -> 0, 1
    adj_no = [[2], [2], [0, 1]]
    assert solve_disjoint_walks_yes(adj_no, 0, 1) is None
    no = solve_disjoint_walks_no(adj_no, 0, 1)
    assert no is not None
    lean_no = render_disjoint_walks_no_lean("bottleneck_no", adj_no, 0, 1, no)
    assert "import Mathlib" in lean_no
    assert check_lean_source(lean_no, policy=STRICT_PRESET).ok

    # CLI round-trip for both YES and NO
    in_yes = tmp_path / "yes.json"
    out_yes = tmp_path / "Yes.lean"
    in_yes.write_text(json.dumps({"adj": adj_yes, "p0": 0, "q0": 2}), encoding="utf-8")
    assert cli_main(["prove-walks", str(in_yes), "--theorem", "w_yes", "-o", str(out_yes)]) == 0

    in_no = tmp_path / "no.json"
    out_no = tmp_path / "No.lean"
    in_no.write_text(json.dumps({"adj": adj_no, "p0": 0, "q0": 1}), encoding="utf-8")
    assert cli_main(["prove-walks", str(in_no), "--theorem", "w_no", "-o", str(out_no)]) == 0
