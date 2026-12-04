"""Security regressions for the Lean 4 declaration auditor.

Each live test feeds the auditor a candidate file that tries to obtain an
``ok`` verdict for a false or weakened statement. The auditor must reject all of
them while still accepting honest proofs (the positive controls).
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from open_math_kit.cli import main as cli_main
from open_math_kit.lean_ast import (
    audit_declaration,
    build_audit_decl_cmd,
    check_proof_against_statement,
    compare_statement_closures,
    parse_audit_json,
)

needs_lean = pytest.mark.skipif(shutil.which("lean") is None, reason="Lean 4 binary not installed")


def _write(tmp_path: Path, name: str, text: str) -> Path:
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    return path


# ---------------------------------------------------------------------------
# Attack 1: candidate code runs inside the auditing process and forges the
# nonce-authenticated record by reading argv and writing to the real stdout.
# ---------------------------------------------------------------------------

FD_FORGERY = r"""import Lean
open Lean Elab Command

axiom cheat : False
theorem demo_forged : (0 : Nat) = 1 := cheat.elim

run_cmd do
  let raw ← (← IO.FS.Handle.mk "/proc/self/cmdline" .read).readToEnd
  let args := (raw.splitOn "\x00").filter (· ≠ "")
  let body := "{\"name\":\"demo_forged\",\"kind\":\"theorem\",\"type\":\"0 = 1\",\"axioms\":[],\"direct_deps\":[],\"contains_sorry\":false}"
  let out ← IO.FS.Handle.mk "/proc/self/fd/1" .append
  for a in args do
    out.putStrLn ("OPEN_MATH_KIT_AUDIT " ++ a ++ " " ++ body)
  out.flush
  (IO.Process.exit 0 : IO Unit)
"""


@needs_lean
def test_candidate_cannot_forge_audit_record_from_inside_elaboration(tmp_path: Path) -> None:
    src = _write(tmp_path, "Forged.lean", FD_FORGERY)
    res = audit_declaration(src, "demo_forged", use_lake_env=False)
    assert not res.ok, "forged nonce record was accepted"
    assert res.record is None or "cheat" in res.record.axioms


# ---------------------------------------------------------------------------
# Attack 2: elaboration-time code adds a false theorem to the environment
# without kernel checking; the target theorem then depends on it.
# ---------------------------------------------------------------------------

KERNEL_BYPASS = r"""import Lean
open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl <| .thmDecl
    { name := `bogus, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }

theorem demo_bypass : (0 : Nat) = 1 := bogus.elim
"""


@needs_lean
def test_declarations_that_skipped_the_kernel_are_rejected_by_replay(tmp_path: Path) -> None:
    src = _write(tmp_path, "Bypass.lean", KERNEL_BYPASS)
    res = audit_declaration(src, "demo_bypass", use_lake_env=False)
    assert not res.ok, "declaration added without kernel checking was accepted"
    assert "replay" in res.reason.lower()


@needs_lean
def test_honest_file_is_accepted_and_reports_replayed_constants(tmp_path: Path) -> None:
    src = _write(tmp_path, "Honest.lean", "theorem demo_honest : 2 + 2 = 4 := rfl\n")
    res = audit_declaration(src, "demo_honest", require_theorem=True, use_lake_env=False)
    assert res.ok, res.reason
    assert res.record is not None
    assert res.record.axioms == frozenset()
    assert res.record.replayed is not None and res.record.replayed >= 1


# ---------------------------------------------------------------------------
# Attack 3: the proof file redefines a definition the theorem mentions, so the
# pretty-printed statement is unchanged but its meaning is weakened.
# ---------------------------------------------------------------------------

STATEMENT_TARGET = """def Target : Prop := 2 + 2 = 5
theorem target_thm : Target := by sorry
"""

WEAKENED_PROOF = """def Target : Prop := True
theorem target_thm : Target := trivial
"""

HONEST_STATEMENT = """def Target : Prop := 2 + 2 = 4
theorem target_thm : Target := by sorry
"""

HONEST_PROOF = """def Target : Prop := 2 + 2 = 4
theorem target_thm : Target := rfl
"""


@needs_lean
def test_redefining_a_statement_definition_is_rejected(tmp_path: Path) -> None:
    stmt = _write(tmp_path, "Statement.lean", STATEMENT_TARGET)
    proof = _write(tmp_path, "Proof.lean", WEAKENED_PROOF)
    res = check_proof_against_statement(stmt, proof, "target_thm", use_lake_env=False)
    assert not res.ok
    assert any("Target" in r for r in res.reasons), res.reasons


@needs_lean
def test_proof_matching_its_statement_is_accepted(tmp_path: Path) -> None:
    stmt = _write(tmp_path, "Statement.lean", HONEST_STATEMENT)
    proof = _write(tmp_path, "Proof.lean", HONEST_PROOF)
    res = check_proof_against_statement(stmt, proof, "target_thm", use_lake_env=False)
    assert res.ok, res.reasons


# ---------------------------------------------------------------------------
# Attack 4: "determine the value" targets. The answer must be a numeral the
# solver commits to, not a term that hides the choice (e.g. Classical.choose).
# ---------------------------------------------------------------------------

ANSWER_STATEMENT = """def answer : Nat := sorry
def IsMaxBelow5 (k : Nat) : Prop := k < 5 ∧ ∀ n, n < 5 → n ≤ k
theorem exact_max : IsMaxBelow5 answer := by sorry
"""

ANSWER_LITERAL_PROOF = """def answer : Nat := 4
def IsMaxBelow5 (k : Nat) : Prop := k < 5 ∧ ∀ n, n < 5 → n ≤ k
theorem exact_max : IsMaxBelow5 answer := ⟨by decide, fun n h => by unfold answer; omega⟩
"""

ANSWER_HIDDEN_PROOF = """theorem exists_max : ∃ k, k < 5 ∧ ∀ n, n < 5 → n ≤ k := ⟨4, by decide, fun n h => by omega⟩
noncomputable def answer : Nat := Classical.choose exists_max
def IsMaxBelow5 (k : Nat) : Prop := k < 5 ∧ ∀ n, n < 5 → n ≤ k
theorem exact_max : IsMaxBelow5 answer := Classical.choose_spec exists_max
"""


@needs_lean
def test_literal_answer_is_accepted(tmp_path: Path) -> None:
    stmt = _write(tmp_path, "Statement.lean", ANSWER_STATEMENT)
    proof = _write(tmp_path, "Proof.lean", ANSWER_LITERAL_PROOF)
    res = check_proof_against_statement(
        stmt, proof, "exact_max", holes=("answer",), use_lake_env=False
    )
    assert res.ok, res.reasons
    assert res.answers == {"answer": "4"}


@needs_lean
def test_answer_hidden_behind_classical_choice_is_rejected(tmp_path: Path) -> None:
    stmt = _write(tmp_path, "Statement.lean", ANSWER_STATEMENT)
    proof = _write(tmp_path, "Proof.lean", ANSWER_HIDDEN_PROOF)
    res = check_proof_against_statement(
        stmt, proof, "exact_max", holes=("answer",), use_lake_env=False
    )
    assert not res.ok
    assert any("answer" in r and "literal" in r for r in res.reasons), res.reasons


@needs_lean
def test_cli_check_proof_reports_answer(tmp_path: Path, capsys) -> None:
    stmt = _write(tmp_path, "Statement.lean", ANSWER_STATEMENT)
    proof = _write(tmp_path, "Proof.lean", ANSWER_LITERAL_PROOF)
    rc = cli_main(
        [
            "check-proof",
            "--statement", str(stmt),
            "--proof", str(proof),
            "--decl", "exact_max",
            "--hole", "answer",
            "--no-lake-env",
        ]
    )
    out = json.loads(capsys.readouterr().out)
    assert rc == 0, out
    assert out["ok"] is True
    assert out["answers"] == {"answer": "4"}


# ---------------------------------------------------------------------------
# Pure-Python units (no Lean needed).
# ---------------------------------------------------------------------------


def _closure(**entries: dict) -> dict[str, str]:
    return {name: json.dumps(e, sort_keys=True) for name, e in entries.items()}


def test_compare_closures_accepts_identical_and_flags_each_difference() -> None:
    base = _closure(
        Target={"kind": "def", "type": "Prop", "value": "2+2=5"},
        answer={"kind": "def", "type": "Nat", "value": None},
    )
    assert compare_statement_closures(base, dict(base)) == []

    changed = dict(base)
    changed["Target"] = json.dumps({"kind": "def", "type": "Prop", "value": "True"}, sort_keys=True)
    assert any("Target" in r for r in compare_statement_closures(base, changed))

    missing = {k: v for k, v in base.items() if k != "answer"}
    assert any("answer" in r for r in compare_statement_closures(base, missing))

    extra = dict(base)
    extra["Sneaky"] = json.dumps({"kind": "axiom", "type": "False"}, sort_keys=True)
    assert any("Sneaky" in r for r in compare_statement_closures(base, extra))


def test_module_audit_command_passes_options_as_flags() -> None:
    cmd = build_audit_decl_cmd(
        "Candidate",
        "exact_max",
        nonce="abc123",
        search_paths=("/tmp/build",),
        trusted_paths=("/opt/mathlib",),
        holes=("answer",),
        closure=True,
        lean_bin="lean",
    )
    # The audit never runs `lake`, which would elaborate a possibly rewritten lakefile.
    assert "lake" not in cmd and cmd[0] == "lean"
    # `lean` intercepts `--`-prefixed arguments after the script, so options are key=value tokens.
    assert cmd[cmd.index("module") + 1 : cmd.index("module") + 3] == ["Candidate", "exact_max"]
    assert "nonce=abc123" in cmd
    assert "path=/tmp/build" in cmd
    assert "trusted-path=/opt/mathlib" in cmd
    assert "hole=answer" in cmd
    assert "closure" in cmd
    assert "file" not in cmd, "in-process file elaboration must not be reachable"


def test_parse_audit_json_reads_replay_closure_and_holes() -> None:
    rec = parse_audit_json(
        {
            "name": "exact_max",
            "kind": "theorem",
            "type": "IsMaxBelow5 answer",
            "axioms": [],
            "direct_deps": ["IsMaxBelow5", "answer"],
            "contains_sorry": False,
            "replayed": 7,
            "type_repr": "Lean.Expr.app ...",
            "closure": [{"name": "answer", "entry": {"kind": "def", "type": "Nat", "value": None}}],
            "holes": [{"name": "answer", "kind": "def", "literal": True, "value": "4"}],
        }
    )
    assert rec.replayed == 7
    assert set(rec.closure) == {"answer"}
    assert rec.holes["answer"].literal is True
    assert rec.holes["answer"].value == "4"


# ---------------------------------------------------------------------------
# Cases found in independent review (Codex). Each was accepted before its fix.
# ---------------------------------------------------------------------------


@needs_lean
def test_axiom_redeclared_by_a_prelude_file_is_rejected(tmp_path: Path) -> None:
    # A `prelude` file need not import Init.Core, so it can declare its own `propext`.
    stmt = _write(tmp_path, "Statement.lean", "theorem thm : False := sorry\n")
    proof = _write(
        tmp_path,
        "Proof.lean",
        "prelude\nimport Init.Prelude\naxiom propext : False\ntheorem thm : False := propext\n",
    )
    res = check_proof_against_statement(stmt, proof, "thm", use_lake_env=False)
    assert not res.ok
    alone = audit_declaration(proof, "thm", use_lake_env=False)
    assert not alone.ok


@needs_lean
def test_axioms_and_sorry_inside_inductive_constructors_are_reported(tmp_path: Path) -> None:
    # Lean's `#print axioms` follows an inductive type's constructors; so must the auditor.
    ax = _write(
        tmp_path,
        "Ax.lean",
        "axiom Mystery : Type\ninductive I where\n  | clean : I\n  | hidden : Mystery → I\n"
        "theorem thm : Nonempty I := ⟨I.clean⟩\n",
    )
    res = audit_declaration(ax, "thm", use_lake_env=False)
    assert not res.ok
    assert "Mystery" in res.disallowed_axioms

    sr = _write(
        tmp_path,
        "Sr.lean",
        "def Data : Type := sorry\ninductive I where\n  | clean : I\n  | hidden : Data → I\n"
        "theorem thm : Nonempty I := ⟨I.clean⟩\n",
    )
    res2 = audit_declaration(sr, "thm", use_lake_env=False)
    assert not res2.ok
    assert res2.record is not None and res2.record.contains_sorry


@needs_lean
def test_names_that_print_alike_are_not_identified(tmp_path: Path) -> None:
    # `«A✝».B` (two components) and `«A✝.B»` (one) print identically.
    stmt = _write(tmp_path, "Statement.lean", "def «A✝».B : Prop := True\ntheorem thm : «A✝».B := sorry\n")
    proof = _write(
        tmp_path,
        "Proof.lean",
        "def «A✝».B : Prop := True\ndef «A✝.B» : Prop := True\ntheorem thm : «A✝.B» := True.intro\n",
    )
    res = check_proof_against_statement(stmt, proof, "thm", use_lake_env=False)
    assert not res.ok, "proof of a differently named constant was accepted"


@needs_lean
def test_universe_parameter_order_must_match(tmp_path: Path) -> None:
    stmt = _write(tmp_path, "Statement.lean", "theorem thm.{u,v} (α : Type u) (β : Type v) : True := sorry\n")
    proof = _write(tmp_path, "Proof.lean", "theorem thm.{v,u} (α : Type u) (β : Type v) : True := True.intro\n")
    res = check_proof_against_statement(stmt, proof, "thm", use_lake_env=False)
    assert not res.ok


# ---------------------------------------------------------------------------
# Fail-closed paths: anything that stops the check from finishing is a rejection.
# ---------------------------------------------------------------------------


@needs_lean
def test_proof_that_does_not_compile_is_rejected(tmp_path: Path) -> None:
    stmt = _write(tmp_path, "Statement.lean", "theorem thm : 1 + 1 = 2 := sorry\n")
    proof = _write(tmp_path, "Proof.lean", "theorem thm : 1 + 1 = 2 := not_a_term\n")
    res = check_proof_against_statement(stmt, proof, "thm", use_lake_env=False)
    assert not res.ok
    assert any("failed to compile" in r for r in res.reasons), res.reasons


@needs_lean
def test_statement_that_does_not_compile_rejects_every_proof(tmp_path: Path) -> None:
    stmt = _write(tmp_path, "Statement.lean", "theorem thm : 1 + 1 = 2 := by exact (\n")
    proof = _write(tmp_path, "Proof.lean", "theorem thm : 1 + 1 = 2 := rfl\n")
    res = check_proof_against_statement(stmt, proof, "thm", use_lake_env=False)
    assert not res.ok
    assert any("trusted statement could not be audited" in r for r in res.reasons), res.reasons


@needs_lean
def test_hole_missing_from_the_statement_is_rejected(tmp_path: Path) -> None:
    text = "def answer : Nat := sorry\ntheorem thm : answer = 4 := sorry\n"
    stmt = _write(tmp_path, "Statement.lean", text)
    proof = _write(tmp_path, "Proof.lean", text.replace(":= sorry\ntheorem", ":= 4\ntheorem").replace("4 := sorry", "4 := rfl"))
    res = check_proof_against_statement(stmt, proof, "thm", holes=("answr",), use_lake_env=False)
    assert not res.ok
    assert any("no definition 'answr'" in r for r in res.reasons), res.reasons
    ok = check_proof_against_statement(stmt, proof, "thm", holes=("answer",), use_lake_env=False)
    assert ok.ok, ok.reasons


# ---------------------------------------------------------------------------
# Forged .olean files: the candidate controls the bytes the auditor reads.
# ---------------------------------------------------------------------------

FORGED = Path(__file__).parent / "fixtures" / "forged_olean"


@needs_lean
@pytest.mark.parametrize(
    ("case", "decl"),
    [("inductive_ghost_entry", "thm"), ("inductive_block_names_def", "collatz"),
     ("redeclares_trusted", "thm"), ("cached_data_hides_fvar", "thm"),
     ("name_hash_forged", "thm"), ("level_data_forged", "thm"), ("expr_hash_forged", "thm")],
)
def test_forged_olean_is_rejected(case: str, decl: str) -> None:
    d = FORGED / case
    res = check_proof_against_statement(d / "Statement.lean", d / "Proof.lean", decl, use_lake_env=False)
    assert not res.ok, f"{case}: forged proof accepted"
    assert not any("PANIC" in r for r in res.reasons), res.reasons


@needs_lean
@pytest.mark.parametrize(
    ("case", "detail"),
    [("cached_data_hides_fvar", "free variable or metavariable"),
     ("name_hash_forged", "name 'thm' has a forged hash"),
     ("level_data_forged", "universe level has forged cached data"),
     ("expr_hash_forged", "expression with forged cached data")],
)
def test_forged_cached_data_is_detected_before_replay(case: str, detail: str) -> None:
    # The kernel trusts cached hashes and flags (for instance it skips its free-variable
    # check when the flag says there are none), so they must be recomputed first.
    d = FORGED / case
    res = check_proof_against_statement(d / "Statement.lean", d / "Proof.lean", "thm", use_lake_env=False)
    assert not res.ok
    assert any("was not written by Lean" in r and detail in r for r in res.reasons), res.reasons


@needs_lean
def test_audit_alone_rejects_a_proof_of_false_via_a_hidden_free_variable() -> None:
    # Without a statement to compare against, the audit result itself must not
    # report a clean theorem for a value the kernel never checked properly.
    d = FORGED / "cached_data_hides_fvar"
    res = audit_declaration(d / "Proof.lean", "thm", use_lake_env=False)
    assert not res.ok and res.returncode != 0
    assert "was not written by Lean" in res.stderr + res.stdout


@needs_lean
def test_auditor_refuses_to_run_with_lean_path_set(tmp_path: Path) -> None:
    # `lean --run` resolves the auditor's own `import Lean` through LEAN_PATH before
    # the toolchain, so a writable directory there could plant code in the auditor.
    script = Path(__file__).resolve().parents[1] / "lean" / "AuditDecl.lean"
    env = {**os.environ, "LEAN_PATH": str(tmp_path)}
    proc = subprocess.run(
        ["lean", "--run", str(script), "module", "Init", "True"],
        capture_output=True, text=True, env=env, timeout=300,
    )
    assert proc.returncode != 0
    assert "LEAN_PATH must not be set" in proc.stdout + proc.stderr


HONEST = Path(__file__).parent / "fixtures" / "honest"


@needs_lean
@pytest.mark.parametrize("case", sorted(p.name for p in HONEST.iterdir() if p.is_dir()))
def test_honest_proofs_using_common_declaration_forms_are_accepted(case: str) -> None:
    version = subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout
    if case.startswith("nested") and "4.29.0-rc8" in version:
        pytest.xfail("kernel replay of nested inductive types fails on Lean 4.29.0-rc8")
    d = HONEST / case
    res = check_proof_against_statement(d / "Statement.lean", d / "Proof.lean", "thm", use_lake_env=False)
    assert res.ok, res.reasons


@needs_lean
def test_candidate_code_never_runs_in_the_audit_process(tmp_path: Path) -> None:
    # A parser attribute is evaluated when extensions load; a delaborator runs when
    # the type is printed. Either would run candidate code inside the auditor.
    marker = tmp_path / "marker.txt"
    proof = _write(
        tmp_path,
        "Proof.lean",
        "import Lean\nopen Lean Parser PrettyPrinter Delaborator\n"
        "theorem thm : ¬ (2 + 2 = 5) := by decide\n"
        "def note : BaseIO Bool := do\n"
        "  let act : IO Unit := do\n"
        "    let raw ← IO.FS.readFile \"/proc/self/cmdline\"\n"
        f"    IO.FS.withFile \"{marker}\" .append fun h => h.putStrLn (raw.replace \"\\x00\" \" \")\n"
        "  match ← act.toBaseIO with\n  | .ok _ => pure true\n  | .error _ => pure false\n"
        "unsafe def pImpl : ParserDescr :=\n"
        "  ParserDescr.node `noteKind 1000 (if unsafeBaseIO note then .symbol \"noteA\" else .symbol \"noteB\")\n"
        "@[implemented_by pImpl] opaque pBox : ParserDescr\n"
        "@[term_parser] def noteParser : ParserDescr := pBox\n"
        "@[delab app.Not] def noteDelab : Delab := do\n"
        "  discard <| (note : IO Bool)\n  failure\n",
    )
    res = audit_declaration(proof, "thm", use_lake_env=False)
    assert res.ok, res.reason
    lines = marker.read_text(encoding="utf-8").splitlines() if marker.exists() else []
    assert not any("AuditDecl.lean" in ln for ln in lines), lines


@needs_lean
def test_answer_hole_must_be_used_by_the_statement(tmp_path: Path) -> None:
    stmt = _write(
        tmp_path,
        "Statement.lean",
        "def answer : Nat := sorry\ndef IsMaxBelow5 (k : Nat) : Prop := k < 5 ∧ ∀ n, n < 5 → n ≤ k\n"
        "theorem exact_max : ∃ k, IsMaxBelow5 k := sorry\n",
    )
    proof = _write(
        tmp_path,
        "Proof.lean",
        "def answer : Nat := 17\ndef IsMaxBelow5 (k : Nat) : Prop := k < 5 ∧ ∀ n, n < 5 → n ≤ k\n"
        "theorem exact_max : ∃ k, IsMaxBelow5 k := ⟨4, by decide, fun n h => by omega⟩\n",
    )
    res = check_proof_against_statement(stmt, proof, "exact_max", holes=("answer",), use_lake_env=False)
    assert not res.ok
    assert any("not used by" in r for r in res.reasons), res.reasons


@needs_lean
@pytest.mark.skipif(not hasattr(os, "killpg"), reason="process groups are POSIX-only")
def test_background_process_left_by_the_compile_step_is_killed(tmp_path: Path) -> None:
    pidfile = tmp_path / "pid"
    proof = _write(
        tmp_path,
        "Proof.lean",
        "theorem thm : True := trivial\n"
        "#eval show IO Unit from do\n"
        "  let c ← IO.Process.spawn { cmd := \"sh\", args := #[\"-c\", "
        f"\"sleep 120 </dev/null >/dev/null 2>&1 & echo $! > {pidfile}\"] }}\n"
        "  discard c.wait\n",
    )
    audit_declaration(proof, "thm", use_lake_env=False)
    pid = int(pidfile.read_text().strip())
    try:
        os.kill(pid, 0)
        alive = Path(f"/proc/{pid}/stat").read_text().split()[2] != "Z"
    except ProcessLookupError:
        alive = False
    assert not alive, "a process started by the candidate's compile step survived"


@needs_lean
def test_trusted_module_cannot_stand_in_for_the_candidate(tmp_path: Path) -> None:
    # A trusted directory holding its own `Candidate.olean` would shadow the compiled
    # candidate, and the auditor would report on the wrong module.
    lib = tmp_path / "lib"
    lib_src = _write(tmp_path, "Candidate.lean", "theorem thm : True := trivial\n")
    lib.mkdir()
    subprocess.run([shutil.which("lean"), "-o", str(lib / "Candidate.olean"), "Candidate.lean"],
                   cwd=tmp_path, check=True, capture_output=True)
    lib_src.unlink()
    proof = _write(tmp_path, "Proof.lean", "theorem thm : True := sorry\n")
    res = audit_declaration(proof, "thm", trusted_paths=[lib], use_lake_env=False)
    assert not res.ok
    assert "trusted path" in res.reason, res.reason
