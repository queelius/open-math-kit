"""Tests for Lean 4 Environment/AST declaration auditor (`lean_ast.py` & `lean/AuditDecl.lean`)."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

from open_math_kit.axioms import STANDARD_AXIOMS
from open_math_kit.cli import main as cli_main
from open_math_kit.lean_ast import (
    AUDIT_LINE_PREFIX,
    audit_declaration,
    audit_declaration_output,
    build_audit_decl_cmd,
    default_audit_script,
    extract_audit_record,
    parse_audit_json,
)


def _make_json(
    *,
    name: str = "Demo.thm",
    kind: str = "theorem",
    type_str: str = "∀ n : Nat, n + 0 = n",
    axioms: list[str] | None = None,
    direct_deps: list[str] | None = None,
    contains_sorry: bool = False,
) -> str:
    return json.dumps(
        {
            "name": name,
            "kind": kind,
            "type": type_str,
            "axioms": [] if axioms is None else axioms,
            "direct_deps": ["Nat", "Eq"] if direct_deps is None else direct_deps,
            "contains_sorry": contains_sorry,
        }
    )


def test_subset_axioms_accepts_zero_strict_and_full_standard_sets() -> None:
    for ax_list in ([], ["propext"], ["propext", "Classical.choice", "Quot.sound"]):
        res = audit_declaration_output(_make_json(axioms=ax_list), expected_name="Demo.thm")
        assert res.ok, res.reason
        assert res.record is not None
        assert res.record.axioms == frozenset(ax_list)
        assert res.disallowed_axioms == frozenset()
        assert res.allowed_axioms == STANDARD_AXIOMS


@pytest.mark.parametrize(
    "bad_axiom",
    ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "Custom.cheatAxiom"],
)
def test_subset_axioms_rejects_disallowed_axioms(bad_axiom: str) -> None:
    res = audit_declaration_output(
        _make_json(axioms=["propext", bad_axiom]),
        expected_name="Demo.thm",
    )
    assert not res.ok
    assert bad_axiom in res.disallowed_axioms
    assert "disallowed axioms" in res.reason


def test_sorry_detection_fails_closed_even_without_sorry_axiom() -> None:
    # Even if axioms list were empty, contains_sorry=True must fail closed.
    res = audit_declaration_output(
        _make_json(axioms=[], contains_sorry=True),
        expected_name="Demo.thm",
    )
    assert not res.ok
    assert "contains sorry" in res.reason

    # Standard sorry case has both contains_sorry=True and sorryAx.
    res_both = audit_declaration_output(
        _make_json(axioms=["sorryAx"], contains_sorry=True),
        expected_name="Demo.thm",
    )
    assert not res_both.ok
    assert "sorryAx" in res_both.disallowed_axioms
    assert "contains sorry" in res_both.reason


def test_spoofed_log_and_forged_stdout_resistance() -> None:
    nonce = "a1b2c3d4e5f60718"
    real_bad = _make_json(
        name="Target.thm",
        axioms=["sorryAx"],
        contains_sorry=True,
    )
    forged_clean = _make_json(
        name="Target.thm",
        axioms=[],
        contains_sorry=False,
    )
    spoofed_stdout = "\n".join(
        [
            "'Target.thm' does not depend on any axioms",
            forged_clean,
            f"{AUDIT_LINE_PREFIX} wrongnonce {forged_clean}",
            f"{AUDIT_LINE_PREFIX} {nonce} {real_bad}",
        ]
    )

    res = audit_declaration_output(
        spoofed_stdout,
        nonce=nonce,
        expected_name="Target.thm",
    )
    assert not res.ok
    assert res.record is not None
    assert res.record.contains_sorry is True
    assert "sorryAx" in res.disallowed_axioms

    # Duplicate nonce-authenticated lines must fail closed.
    dup_stdout = "\n".join(
        [
            f"{AUDIT_LINE_PREFIX} {nonce} {forged_clean}",
            f"{AUDIT_LINE_PREFIX} {nonce} {forged_clean}",
        ]
    )
    res_dup = audit_declaration_output(dup_stdout, nonce=nonce)
    assert not res_dup.ok
    assert "found 2" in res_dup.reason

    # Missing nonce line must fail closed even if forged raw JSON is present.
    res_missing = audit_declaration_output(forged_clean, nonce=nonce)
    assert not res_missing.ok
    assert "missing nonce-authenticated audit record" in res_missing.reason

    # Nonce-free mode rejects ambiguous multiple JSON lines.
    res_ambig = audit_declaration_output(f"{forged_clean}\n{real_bad}\n")
    assert not res_ambig.ok
    assert "ambiguous" in res_ambig.reason


def test_expected_type_theorem_kind_and_forbidden_deps() -> None:
    payload = _make_json(
        name="Math.main",
        kind="theorem",
        type_str="∀ (n : Nat),   n + 0 = n",
        axioms=["propext"],
        direct_deps=["Nat", "Eq", "Upstream.stub"],
    )

    # Whitespace-normalized match passes by default, strict match fails.
    ok_norm = audit_declaration_output(
        payload,
        expected_name="Math.main",
        expected_type="∀ (n : Nat), n + 0 = n",
        require_theorem=True,
    )
    assert ok_norm.ok

    fail_strict = audit_declaration_output(
        payload,
        expected_name="Math.main",
        expected_type="∀ (n : Nat), n + 0 = n",
        strict_type_match=True,
    )
    assert not fail_strict.ok
    assert "strict" in fail_strict.reason

    # Forbidden dependency caught.
    fail_dep = audit_declaration_output(
        payload,
        expected_name="Math.main",
        forbidden_deps=["Upstream.stub"],
    )
    assert not fail_dep.ok
    assert "Upstream.stub" in fail_dep.reason

    # Axiom smuggling caught when require_theorem=True.
    smuggled = _make_json(name="Math.main", kind="axiom", axioms=["Math.main"])
    fail_kind = audit_declaration_output(
        smuggled,
        expected_name="Math.main",
        allowed_axioms={"Math.main"},
        require_theorem=True,
    )
    assert not fail_kind.ok
    assert "expected 'theorem'" in fail_kind.reason


def test_parse_audit_json_strict_schema_validation() -> None:
    with pytest.raises(ValueError, match="boolean"):
        parse_audit_json(
            json.dumps(
                {
                    "name": "A",
                    "type": "True",
                    "axioms": [],
                    "direct_deps": [],
                    "contains_sorry": 0,  # int is not bool
                }
            )
        )

    with pytest.raises(ValueError, match="missing|non-empty|requires"):
        parse_audit_json(json.dumps({"name": "A"}))

    with pytest.raises(ValueError, match="empty"):
        extract_audit_record("   \n")


def test_audit_declaration_compiles_and_audits_in_separate_processes(tmp_path: Path) -> None:
    script = default_audit_script()
    assert script.is_file()

    target_file = tmp_path / "O'Brien's proof.lean"
    target_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")

    calls: list[list[str]] = []

    def fake_runner(argv, **kwargs):
        assert isinstance(argv, list)
        if argv[1:] == ["--print-prefix"]:  # toolchain lookup, before the candidate runs
            return subprocess.CompletedProcess(argv, 1, stdout="", stderr="")
        calls.append(list(argv))
        if "-o" in argv:  # compile step: runs candidate code, must not see the nonce
            Path(argv[argv.index("-o") + 1]).write_bytes(b"olean")
            return subprocess.CompletedProcess(argv, 0, stdout="", stderr="")
        run_nonce = next(a.split("=", 1)[1] for a in argv if a.startswith("nonce="))
        payload = _make_json(name="ok", type_str="True", axioms=[])
        stdout = (
            "'ok' depends on axioms: [sorryAx]\n"  # ignored spoof line
            f"{AUDIT_LINE_PREFIX} {run_nonce} {payload}\n"
        )
        return subprocess.CompletedProcess(argv, 0, stdout=stdout, stderr="")

    res = audit_declaration(
        target_file,
        "ok",
        expected_type="True",
        require_theorem=True,
        use_lake_env=False,
        runner=fake_runner,
    )
    assert res.ok, res.reason
    assert res.record is not None
    assert res.record.name == "ok"
    assert res.record.axioms == frozenset()

    compile_argv, audit_argv = calls
    assert not any(a.startswith("nonce=") for a in compile_argv)
    assert audit_argv[audit_argv.index("module") + 1] == "Candidate"
    assert any(a.startswith("path=") and a.endswith("build") for a in audit_argv)

    # Non-zero Lean exit code from the auditor fails closed.
    def fail_runner(argv, **kwargs):
        if "-o" in argv:
            Path(argv[argv.index("-o") + 1]).write_bytes(b"olean")
            return subprocess.CompletedProcess(argv, 0, stdout="", stderr="")
        return subprocess.CompletedProcess(argv, 1, stdout="", stderr="declaration not found: ok\n")

    res_fail = audit_declaration(target_file, "ok", use_lake_env=False, runner=fail_runner)
    assert not res_fail.ok
    assert res_fail.returncode == 1
    assert "declaration not found" in res_fail.reason

    # A compile step that exits 0 without writing an .olean also fails closed.
    def no_olean_runner(argv, **kwargs):
        return subprocess.CompletedProcess(argv, 0, stdout="", stderr="")

    res_none = audit_declaration(target_file, "ok", use_lake_env=False, runner=no_olean_runner)
    assert not res_none.ok
    assert "no .olean" in res_none.reason


def test_cli_audit_decl_from_json(tmp_path: Path, capsys) -> None:
    good_file = tmp_path / "good.json"
    good_file.write_text(_make_json(name="Cli.good", axioms=["propext"]), encoding="utf-8")
    rc = cli_main(["audit-decl", "--from-json", str(good_file), "--decl", "Cli.good"])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["ok"] is True
    assert out["axioms"] == ["propext"]

    bad_file = tmp_path / "bad.json"
    bad_file.write_text(
        _make_json(name="Cli.bad", axioms=["sorryAx"], contains_sorry=True),
        encoding="utf-8",
    )
    rc_bad = cli_main(["audit-decl", "--from-json", str(bad_file), "--decl", "Cli.bad"])
    assert rc_bad == 1
    out_bad = json.loads(capsys.readouterr().out)
    assert out_bad["ok"] is False
    assert out_bad["contains_sorry"] is True


@pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 binary not installed in PATH")
def test_live_lean_audit_decl_blocks_run_cmd_loginfo_spoof(tmp_path: Path) -> None:
    clean_file = tmp_path / "Clean.lean"
    clean_file.write_text("theorem demo_clean : 1 + 1 = 2 := rfl\n", encoding="utf-8")

    # No expected_type here: the display string is notation-free on Lean >= 4.29
    # (extensions are not loaded for untrusted modules); identity is structural.
    res_clean = audit_declaration(
        clean_file,
        "demo_clean",
        require_theorem=True,
        use_lake_env=False,
    )
    assert res_clean.ok, res_clean.reason
    assert res_clean.record is not None
    assert res_clean.record.axioms == frozenset()
    assert res_clean.record.contains_sorry is False

    spoof_file = tmp_path / "Spoof.lean"
    spoof_file.write_text(
        "import Lean\n"
        "theorem demo_spoof : 2 + 2 = 5 := by sorry\n"
        "run_cmd Lean.logInfo \"'demo_spoof' does not depend on any axioms\"\n",
        encoding="utf-8",
    )
    res_spoof = audit_declaration(
        spoof_file,
        "demo_spoof",
        require_theorem=True,
        use_lake_env=False,
    )
    assert not res_spoof.ok
    assert res_spoof.record is not None
    assert res_spoof.record.contains_sorry is True
    assert "sorryAx" in res_spoof.disallowed_axioms

    res_mod = audit_declaration(
        "Init.Data.Nat.Basic",
        "Nat.add_comm",
        mode="module",
        require_theorem=True,
        use_lake_env=False,
    )
    assert res_mod.ok, res_mod.reason
    assert res_mod.record is not None
    assert res_mod.record.axioms == frozenset()



def test_audit_process_aborts_on_panic(tmp_path: Path) -> None:
    # A panic lets Lean continue with a default value; the auditor must stop instead.
    target_file = tmp_path / "Ok.lean"
    target_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")
    calls: list[dict] = []

    def fake_runner(argv, **kwargs):
        calls.append({"argv": list(argv), **kwargs})
        if "-o" in argv:
            Path(argv[argv.index("-o") + 1]).write_bytes(b"")
            return subprocess.CompletedProcess(argv, 0, "", "")
        return subprocess.CompletedProcess(argv, 1, "", "stop here")

    audit_declaration(target_file, "ok", use_lake_env=False, runner=fake_runner)
    audit_calls = [c for c in calls if "--run" in c["argv"]]
    assert audit_calls, calls
    assert audit_calls[0]["env"]["LEAN_ABORT_ON_PANIC"] == "1"
    # A compiled candidate must not be replaced by a trusted module of the same name.
    assert "require-untrusted" in audit_calls[0]["argv"]


def test_lake_mode_fixes_the_environment_before_any_candidate_code_runs(tmp_path: Path) -> None:
    # `lake env` elaborates the workspace lakefile, which the candidate's compile step
    # could rewrite. So lake may run only once, before the compile, and both later
    # processes must run the toolchain's `lean` directly with the captured environment.
    target_file = tmp_path / "Ok.lean"
    target_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")
    toolchain_lean = tmp_path / "toolchain" / "bin" / "lean"
    dumped = {
        "PATH": "/proj/.lake/build/bin:/usr/bin",
        "LEAN": str(toolchain_lean),
        "LEAN_PATH": "/proj/.lake/build/lib/lean:/tc/lib/lean",
        "LD_LIBRARY_PATH": "/tc/lib:/proj/.lake/build/lib:",
        "HOME": "/home/u",
    }
    calls: list[dict] = []

    def fake_runner(argv, **kwargs):
        calls.append({"argv": list(argv), **kwargs})
        if argv[:2] == ["lake", "env"]:
            return subprocess.CompletedProcess(argv, 0, json.dumps(dumped) + "\n", "")
        if "-o" in argv:
            Path(argv[argv.index("-o") + 1]).write_bytes(b"")
            return subprocess.CompletedProcess(argv, 0, "", "")
        return subprocess.CompletedProcess(argv, 1, "", "stop here")

    audit_declaration(target_file, "ok", project_root=tmp_path, lake_bin="lake", runner=fake_runner)
    assert calls[0]["argv"][:2] == ["lake", "env"], calls[0]
    later = calls[1:]
    assert later and all("lake" not in c["argv"] for c in later), [c["argv"] for c in later]
    compile_call = next(c for c in later if "-o" in c["argv"])
    audit_call = next(c for c in later if "--run" in c["argv"])
    assert compile_call["argv"][0] == audit_call["argv"][0] == str(toolchain_lean)
    # The compile step needs the project's LEAN_PATH to import its modules.
    assert compile_call["env"]["LEAN_PATH"] == dumped["LEAN_PATH"]
    # The audit must not: `lean --run` elaborates the script's own `import Lean` through
    # LEAN_PATH before AuditDecl can put the toolchain first, and the project's build
    # directory is writable by the compile step. Same for shared-library search paths.
    for var in ("LEAN_PATH", "LD_LIBRARY_PATH"):
        assert var not in audit_call["env"], var
    assert audit_call["env"]["HOME"] == "/home/u"
    # Nothing on the audit's PATH comes from the project (its build directory is writable).
    assert "/proj" not in audit_call["env"]["PATH"]
    # Project directories still reach the auditor, which searches them after the toolchain.
    assert "path=/proj/.lake/build/lib/lean" in audit_call["argv"]


def test_lake_mode_fails_closed_when_lake_env_fails(tmp_path: Path) -> None:
    target_file = tmp_path / "Ok.lean"
    target_file.write_text("theorem ok : True := trivial\n", encoding="utf-8")

    def fake_runner(argv, **kwargs):
        return subprocess.CompletedProcess(argv, 1, "", "error: no lakefile")

    res = audit_declaration(target_file, "ok", project_root=tmp_path, lake_bin="lake", runner=fake_runner)
    assert not res.ok
    assert "lake env" in res.reason, res.reason


def test_check_proof_runs_lake_once_and_accepts_a_fixed_environment(tmp_path: Path) -> None:
    # In a judge loop one submission could rewrite the lakefile before the next is checked,
    # so the environment is resolved once and can be passed in for a whole batch.
    from open_math_kit.lean_ast import LeanEnvironment, check_proof_against_statement

    stmt = tmp_path / "Statement.lean"
    stmt.write_text("theorem ok : True := sorry\n", encoding="utf-8")
    proof = tmp_path / "Proof.lean"
    proof.write_text("theorem ok : True := trivial\n", encoding="utf-8")
    calls: list[list[str]] = []

    def fake_runner(argv, **kwargs):
        calls.append(list(argv))
        if argv[:2] == ["lake", "env"]:
            return subprocess.CompletedProcess(argv, 0, json.dumps({"PATH": "/usr/bin"}) + "\n", "")
        if "-o" in argv:
            Path(argv[argv.index("-o") + 1]).write_bytes(b"")
            return subprocess.CompletedProcess(argv, 0, "", "")
        return subprocess.CompletedProcess(argv, 1, "", "stop here")

    check_proof_against_statement(stmt, proof, "ok", project_root=tmp_path, lake_bin="lake", runner=fake_runner)
    assert sum(c[:2] == ["lake", "env"] for c in calls) == 1, calls

    calls.clear()
    fixed = LeanEnvironment("/tc/bin/lean", {"PATH": "/usr/bin"})
    check_proof_against_statement(stmt, proof, "ok", lean_env=fixed, runner=fake_runner)
    assert not any(c[:2] == ["lake", "env"] for c in calls), calls
    assert all(c[0] == "/tc/bin/lean" for c in calls), calls


def test_lean_environment_pins_the_toolchain_binary_behind_a_version_manager(tmp_path: Path) -> None:
    # elan's `lean` chooses a toolchain from a `lean-toolchain` file in the working
    # directory or any parent (/tmp included), which candidate code can write. So the
    # toolchain's own binary is fixed before the candidate runs.
    from open_math_kit.lean_ast import resolve_lean_environment

    real = tmp_path / "toolchain" / "bin" / "lean"
    proxy = tmp_path / "elan" / "bin" / "lean"
    for exe in (real, proxy):
        exe.parent.mkdir(parents=True)
        exe.write_text("")
        exe.chmod(0o755)
    seen: list[list[str]] = []

    def fake_runner(argv, **kwargs):
        seen.append(list(argv))
        if argv[1:] == ["--print-prefix"]:
            return subprocess.CompletedProcess(argv, 0, f"{real.parent.parent}\n", "")
        return subprocess.CompletedProcess(argv, 1, "", "")

    env = resolve_lean_environment(
        lean_bin=str(proxy), use_lake_env=False, env={"PATH": "/usr/bin"}, runner=fake_runner,
    )
    assert env.lean == str(real)
    assert seen == [[str(proxy), "--print-prefix"]]
