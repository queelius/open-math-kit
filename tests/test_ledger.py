"""Tests for generalized contribution ledger and deterministic STATE.md renderer."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from open_math_kit.cli import main as cli_main
from open_math_kit.ledger import (
    STATE_BANNER,
    LedgerError,
    check_state_file,
    load_ledger,
    parse_simple_yaml,
    render_state_markdown,
    summarize_ledger,
    validate_record,
    write_state_file,
)


def _sample_entries() -> list[dict]:
    return [
        {
            "id": "T-002",
            "status": "verified",
            "claim": "Monotone lower bound for family B",
            "proof_file": "proofs/T002.lean",
            "platform": "pequalnp",
            "family": "monotone",
            "disclosures": ["Native C++ certificate replayed in Lean 4 kernel"],
        },
        {
            "id": "T-001",
            "status": "merged",
            "title": "Exact 7-variable circuit size | bound",
            "proof_file": "proofs/T001.lean",
            "platform": "pequalnp",
            "family": "exact_size",
        },
        {
            "id": "T-003",
            "status": "merged",
            "title": "Counterexample disproof for conjecture C",
            "proof_file": "proofs/T003.lean",
            "platform": "lefttosolve",
            "family": "combinatorics",
            "disclosures": ["AI-assisted proof", "Checked with lean4checker"],
        },
    ]


def test_load_ledger_from_json_and_deterministic_rendering(tmp_path: Path) -> None:
    entries = _sample_entries()
    p_a = tmp_path / "a.json"
    p_b = tmp_path / "b.json"
    p_a.write_text(json.dumps({"entries": entries}, indent=2), encoding="utf-8")
    p_b.write_text(json.dumps(list(reversed(entries)), indent=2), encoding="utf-8")

    rec_a = load_ledger(p_a)
    rec_b = load_ledger(p_b)
    assert rec_a == rec_b
    assert [r.id for r in rec_a] == ["T-001", "T-002", "T-003"]
    assert rec_a[1].claim == "Monotone lower bound for family B"

    summary = summarize_ledger(rec_a)
    assert summary.total == 3
    assert summary.by_status == {"merged": 2, "verified": 1}
    assert summary.by_platform == {"lefttosolve": 1, "pequalnp": 2}
    assert summary.by_family == {"combinatorics": 1, "exact_size": 1, "monotone": 1}
    assert summary.with_disclosures == 2

    md_a = render_state_markdown(rec_a, title="Formal Proofs State", source_label="ledger.json")
    md_b = render_state_markdown(rec_b, title="Formal Proofs State", source_label="ledger.json")
    assert md_a == md_b
    assert md_a.startswith(STATE_BANNER + "\n")
    assert "## Summary by status" in md_a
    assert "## Summary by platform" in md_a
    assert "## Summary by family" in md_a
    assert r"Exact 7-variable circuit size \| bound" in md_a
    assert "AI-assisted proof; Checked with lean4checker" in md_a


def test_stdlib_yaml_parser_and_load_yaml_ledger(tmp_path: Path) -> None:
    yaml_text = """
# Contribution ledger
entries:
  - id: Y-002
    status: proved
    claim: "Second theorem: colon inside quotes"
    proof_file: proofs/Y002.lean
    platform: prove2me
    family: number_theory
    disclosures:
      - "SAT-assisted witness"
      - "Zero custom axioms"
  - id: Y-001
    status: merged
    title: First theorem
    proof_file: proofs/Y001.lean
    platform: pequalnp
    disclosures: ["Lean 4.16 verified"]
"""
    # Directly exercise the zero-dependency stdlib YAML parser.
    parsed = parse_simple_yaml(yaml_text)
    assert isinstance(parsed, dict)
    assert len(parsed["entries"]) == 2
    assert parsed["entries"][0]["claim"] == "Second theorem: colon inside quotes"
    assert parsed["entries"][0]["disclosures"] == ["SAT-assisted witness", "Zero custom axioms"]
    assert parsed["entries"][1]["disclosures"] == ["Lean 4.16 verified"]

    yaml_path = tmp_path / "contributions.yaml"
    yaml_path.write_text(yaml_text, encoding="utf-8")
    records = load_ledger(yaml_path)
    assert [r.id for r in records] == ["Y-001", "Y-002"]
    summary = summarize_ledger(records)
    assert summary.by_family == {"(unspecified)": 1, "number_theory": 1}


def test_load_ledger_from_directory_of_per_item_json(tmp_path: Path) -> None:
    records_dir = tmp_path / "records"
    (records_dir / "item_b").mkdir(parents=True)
    (records_dir / "item_a").mkdir(parents=True)
    (records_dir / "item_b" / "record.json").write_text(
        json.dumps(
            {
                "id": "D-002",
                "status": "verified",
                "claim": "Item two",
                "proof_file": "proofs/D002.lean",
            }
        ),
        encoding="utf-8",
    )
    (records_dir / "item_a" / "record.json").write_text(
        json.dumps(
            {
                "id": "D-001",
                "status": "merged",
                "title": "Item one",
                "proof_file": "proofs/D001.lean",
            }
        ),
        encoding="utf-8",
    )

    records = load_ledger(records_dir)
    assert [r.id for r in records] == ["D-001", "D-002"]
    summary = summarize_ledger(records)
    # Neither platform nor family was set, so those optional tables are omitted.
    assert summary.by_platform == {}
    assert summary.by_family == {}
    md = render_state_markdown(records)
    assert "## Summary by platform" not in md
    assert "## Summary by family" not in md


def test_validation_errors_and_duplicate_id_rejection(tmp_path: Path) -> None:
    with pytest.raises(LedgerError, match="title.*claim"):
        validate_record({"id": "X-1", "status": "proved", "proof_file": "p.lean"})

    with pytest.raises(LedgerError, match="proof_file"):
        validate_record({"id": "X-1", "status": "proved", "title": "T"})

    with pytest.raises(LedgerError, match="disclosures"):
        validate_record(
            {
                "id": "X-1",
                "status": "proved",
                "title": "T",
                "proof_file": "p.lean",
                "disclosures": [123],
            }
        )

    dup_path = tmp_path / "dup.json"
    dup_path.write_text(
        json.dumps(
            [
                {"id": "DUP", "status": "proved", "title": "A", "proof_file": "a.lean"},
                {"id": "DUP", "status": "merged", "title": "B", "proof_file": "b.lean"},
            ]
        ),
        encoding="utf-8",
    )
    with pytest.raises(LedgerError, match="duplicate contribution id"):
        load_ledger(dup_path)


def test_state_check_passes_when_fresh_and_fails_with_diff_when_stale(tmp_path: Path) -> None:
    ledger_path = tmp_path / "contributions.json"
    ledger_path.write_text(json.dumps({"entries": _sample_entries()}), encoding="utf-8")
    state_path = tmp_path / "STATE.md"

    # Missing STATE.md fails with unified diff.
    missing = check_state_file(ledger_path, state_path)
    assert not missing.ok
    assert "does not exist" in missing.reason
    assert "+<!-- generated by open-math-kit render-state -->" in missing.diff

    # Writing STATE.md makes --check pass cleanly.
    write_state_file(ledger_path, state_path)
    fresh = check_state_file(ledger_path, state_path)
    assert fresh.ok
    assert fresh.diff == ""

    # Hand-editing STATE.md causes staleness failure with clear unified diff.
    original = state_path.read_text(encoding="utf-8")
    state_path.write_text(original.replace("Total contributions:** 3", "Total contributions:** 99"), encoding="utf-8")
    stale = check_state_file(ledger_path, state_path)
    assert not stale.ok
    assert "stale" in stale.reason
    assert "- - **Total contributions:** 99" in stale.diff or "-- **Total contributions:** 99" in stale.diff
    assert "+- **Total contributions:** 3" in stale.diff


def test_cli_render_state_and_check_mode(tmp_path: Path, capsys) -> None:
    ledger_path = tmp_path / "ledger.json"
    ledger_path.write_text(json.dumps(_sample_entries()), encoding="utf-8")
    state_path = tmp_path / "STATE.md"

    assert cli_main(["render-state", str(ledger_path), "--output", str(state_path)]) == 0
    assert "Wrote" in capsys.readouterr().out
    assert state_path.read_text(encoding="utf-8").startswith(STATE_BANNER)

    # --check passes on fresh file
    assert cli_main(["render-state", str(ledger_path), "--output", str(state_path), "--check"]) == 0
    assert "up to date" in capsys.readouterr().out

    # Tamper and verify --check exits 1 with diff on stderr
    state_path.write_text("# Stale hand-edited file\n", encoding="utf-8")
    assert cli_main(["render-state", str(ledger_path), "--output", str(state_path), "--check"]) == 1
    captured = capsys.readouterr()
    assert "stale" in captured.err
    assert "--- " in captured.err and "+++ " in captured.err

    # --output - prints directly to stdout
    assert cli_main(["render-state", str(ledger_path), "--output", "-"]) == 0
    assert capsys.readouterr().out.startswith(STATE_BANNER)
