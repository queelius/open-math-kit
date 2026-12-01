"""Tests for sound subset axiom checking and quote-safe batch Lean verification."""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from open_math_kit.axioms import (
    STANDARD_AXIOMS,
    build_lean4checker_cmd,
    check_axiom_set,
    parse_print_axioms,
    verify_lean_batch,
    verify_olean_with_lean4checker,
)


def test_subset_axioms_accepts_zero_axioms() -> None:
    out = "'Math.trivial_thm' does not depend on any axioms\n"
    res = check_axiom_set(out, theorem="Math.trivial_thm")
    assert res.ok
    assert res.found
    assert res.axioms == frozenset()
    assert res.disallowed == frozenset()


def test_subset_axioms_accepts_propext_only() -> None:
    out = "'Math.propext_only' depends on axioms: [propext]\n"
    res = check_axiom_set(out, theorem="Math.propext_only")
    assert res.ok
    assert res.axioms == frozenset({"propext"})


def test_subset_axioms_accepts_full_standard_set() -> None:
    out = "'Math.classical' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    res = check_axiom_set(out)
    assert res.ok
    assert res.theorem == "Math.classical"
    assert res.axioms == STANDARD_AXIOMS


@pytest.mark.parametrize(
    "bad_axiom",
    ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "MyCustomAxiom"],
)
def test_subset_axioms_rejects_disallowed_axioms(bad_axiom: str) -> None:
    out = f"'Math.bad' depends on axioms: [propext, {bad_axiom}]\n"
    res = check_axiom_set(out, theorem="Math.bad")
    assert not res.ok
    assert bad_axiom in res.disallowed


def test_subset_axioms_fails_on_missing_or_empty_output() -> None:
    assert not check_axiom_set("", theorem="Math.missing").ok
    assert not check_axiom_set("unrelated log line\n").ok
    out = (
        "'A.one' does not depend on any axioms\n"
        "'A.two' depends on axioms: [propext]\n"
    )
    assert not check_axiom_set(out).ok  # ambiguous without theorem name
    assert check_axiom_set(out, theorem="A.one").ok
    assert not check_axiom_set(out, theorem="A.three").ok


def test_parse_print_axioms_handles_empty_bracket_list() -> None:
    parsed = parse_print_axioms("'Empty.thm' depends on axioms: []\n")
    assert parsed == {"Empty.thm": frozenset()}


def test_batch_verifier_quote_safe_and_no_basename_collisions(tmp_path: Path) -> None:
    # Deliberately include apostrophes, spaces, and duplicate basenames across subdirs
    f1 = tmp_path / "dir_a" / "Proof.lean"
    f2 = tmp_path / "dir_b" / "Proof.lean"
    f3 = tmp_path / "O'Brien's dir" / "lemma with 'quotes' and spaces.lean"
    for f in (f1, f2, f3):
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text("theorem ok : True := trivial\n", encoding="utf-8")

    seen_cmds: list[list[str]] = []

    def fake_runner(cmd, **kwargs):
        assert isinstance(cmd, list)
        seen_cmds.append(cmd)
        target = Path(cmd[-1])
        if target == f1:
            stdout = "'A.Proof' does not depend on any axioms\n"
        elif target == f2:
            stdout = "'B.Proof' depends on axioms: [propext]\n"
        else:
            stdout = "'C.Quoted' depends on axioms: [propext, Classical.choice]\n"
        return subprocess.CompletedProcess(cmd, 0, stdout=stdout, stderr="")

    report = verify_lean_batch(
        [f1, f2, f3],
        project_root=tmp_path,
        expected_theorems_by_key={
            "dir_a/Proof.lean": ["A.Proof"],
            "dir_b/Proof.lean": ["B.Proof"],
            "O'Brien's dir/lemma with 'quotes' and spaces.lean": ["C.Quoted"],
        },
        max_workers=3,
        runner=fake_runner,
    )

    assert report.all_ok
    assert report.exit_code == 0
    assert report.passed_count == 3
    assert len(report.results) == 3
    assert set(report.results.keys()) == {
        "dir_a/Proof.lean",
        "dir_b/Proof.lean",
        "O'Brien's dir/lemma with 'quotes' and spaces.lean",
    }
    assert len(seen_cmds) == 3


def test_batch_verifier_never_exits_zero_on_partial_failure(tmp_path: Path) -> None:
    good = tmp_path / "good.lean"
    bad_ax = tmp_path / "bad_ax.lean"
    fail_rc = tmp_path / "fail_rc.lean"
    for f in (good, bad_ax, fail_rc):
        f.write_text("-- stub\n", encoding="utf-8")

    def fake_runner(cmd, **kwargs):
        target = Path(cmd[-1])
        if target == good:
            return subprocess.CompletedProcess(
                cmd, 0, stdout="'T.good' does not depend on any axioms\n", stderr=""
            )
        if target == bad_ax:
            return subprocess.CompletedProcess(
                cmd, 0, stdout="'T.bad' depends on axioms: [sorryAx]\n", stderr=""
            )
        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="type mismatch")

    report = verify_lean_batch(
        [good, bad_ax, fail_rc],
        project_root=tmp_path,
        runner=fake_runner,
    )
    assert not report.all_ok
    assert report.exit_code == 1
    assert report.passed_count == 1
    assert set(report.failed_keys) == {"bad_ax.lean", "fail_rc.lean"}
    assert report.missing_keys == ()


def test_batch_verifier_empty_or_duplicate_fails_closed(tmp_path: Path) -> None:
    empty_report = verify_lean_batch([], project_root=tmp_path)
    assert not empty_report.all_ok
    assert empty_report.exit_code == 1

    f = tmp_path / "dup.lean"
    f.write_text("theorem x : True := trivial\n", encoding="utf-8")
    with pytest.raises(ValueError, match="Duplicate target key"):
        verify_lean_batch([f, f], project_root=tmp_path)


def test_lean4checker_command_and_runner(tmp_path: Path) -> None:
    cmd = build_lean4checker_cmd("MyPkg.Target", lake_bin="lake", fresh=True)
    assert cmd == ["lake", "exe", "lean4checker", "--fresh", "MyPkg.Target"]

    def fake_runner(argv, **kwargs):
        assert argv == cmd
        return subprocess.CompletedProcess(argv, 0, stdout="OK\n", stderr="")

    res = verify_olean_with_lean4checker(
        "MyPkg.Target", project_root=tmp_path, runner=fake_runner
    )
    assert res.ok
    assert res.returncode == 0
