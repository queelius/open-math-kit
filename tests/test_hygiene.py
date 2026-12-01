"""Tests for configurable Lean 4 submission guard and repo hygiene scanner."""

from __future__ import annotations

from pathlib import Path

from open_math_kit.hygiene import (
    LEFTTOSOLVE_PRESET,
    PEQUALNP_PRESET,
    STRICT_PRESET,
    HygienePolicy,
    check_lean_source,
    scan_repo_hygiene,
    strip_lean_comments,
)


def test_strip_lean_comments_nested_and_preserves_lines() -> None:
    src = (
        "-- sorry in line comment\n"
        "/- outer /- nested native_decide -/ still comment\n"
        "   axiom fake : False -/\n"
        "theorem ok : True := trivial\n"
    )
    stripped = strip_lean_comments(src)
    assert "sorry" not in stripped
    assert "native_decide" not in stripped
    assert "axiom" not in stripped
    assert len(stripped.splitlines()) == len(src.splitlines())
    assert "theorem ok : True := trivial" in stripped


def test_default_policy_is_generic_not_hardcoded_to_any_platform() -> None:
    src = (
        "-- Avoid sorry and native_decide!\n"
        "set_option maxHeartbeats 400000 in\n"
        "theorem AnyNamespace.my_lemma : 1 + 1 = 2 := by rfl\n"
    )
    rep = check_lean_source(src)
    assert rep.ok
    assert rep.findings == ()


def test_catches_forbidden_tokens_commands_options_and_limits() -> None:
    bad_src = (
        "set_option linter.unusedVariables false\n"
        "#eval 42\n"
        "theorem bad : True := by\n"
        "  have h : 1 = 1 := by native_decide\n"
        "  sorry\n"
    )
    rep = check_lean_source(bad_src)
    assert not rep.ok
    rules = {f.rule for f in rep.findings}
    assert "disallowed_set_option" in rules
    assert "forbid_hash_command" in rules
    assert "forbidden_token:native_decide" in rules
    assert "forbidden_token:sorry" in rules


def test_numeral_and_size_limits() -> None:
    policy = HygienePolicy(max_bytes=50, max_numeral_digits=6)
    src = "def big : Nat := 1234567890123456789012345678901234567890\n"
    rep = check_lean_source(src, policy=policy)
    assert not rep.ok
    rules = {f.rule for f in rep.findings}
    assert "max_bytes" in rules
    assert "max_numeral_digits" in rules


def test_presets_enforce_platform_specific_rules() -> None:
    oma_ok = "theorem OMA.solution : True := by trivial\n"
    assert check_lean_source(oma_ok, policy=LEFTTOSOLVE_PRESET).ok

    oma_quote = 'theorem OMA.solution : String := "hello"\n'
    rep_quote = check_lean_source(oma_quote, policy=LEFTTOSOLVE_PRESET)
    assert not rep_quote.ok
    assert any(f.rule == "forbid_double_quotes" for f in rep_quote.findings)

    pnp_ok = "theorem PEqualNP.Outside.L_meta_1 : True := by trivial\n"
    assert check_lean_source(pnp_ok, policy=PEQUALNP_PRESET).ok
    assert not check_lean_source(oma_ok, policy=PEQUALNP_PRESET).ok

    strict_bad = "attribute [simp] Nat.add_zero\n"
    assert not check_lean_source(strict_bad, policy=STRICT_PRESET).ok


def test_scan_repo_hygiene_detects_leaks_and_passes_clean_tree(tmp_path: Path) -> None:
    clean = tmp_path / "clean.py"
    clean.write_text("x = 1 + 2\n", encoding="utf-8")
    assert scan_repo_hygiene(tmp_path).ok

    leaked = tmp_path / "oops.txt"
    home_sample = "/" + "home" + "/alice/work"
    scratch_sample = "/" + "scratch" + "/bob/run"
    leaked.write_text(
        f"cache={home_sample}\nscratch={scratch_sample}\n", encoding="utf-8"
    )
    rep = scan_repo_hygiene(tmp_path)
    assert not rep.ok
    rules = {f.rule for f in rep.findings}
    assert "abs_home_path" in rules
    assert "abs_scratch_path" in rules


def test_this_repository_passes_public_hygiene_scan() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    rep = scan_repo_hygiene(repo_root)
    assert rep.ok, f"Repo hygiene violations: {rep.findings}"
