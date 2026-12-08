"""Command-line interface for open-math-kit."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Sequence

from open_math_kit.axioms import STANDARD_AXIOMS, check_axiom_set
from open_math_kit.certs import (
    render_3col_unsat_lean,
    render_disjoint_walks_no_lean,
    render_disjoint_walks_yes_lean,
    solve_3col_unsat,
    solve_disjoint_walks_no,
    solve_disjoint_walks_yes,
)
from open_math_kit.cluster import (
    JobRequirements,
    detect_local_node,
    parse_clab_status,
    select_node,
)
from open_math_kit.hygiene import (
    LEFTTOSOLVE_PRESET,
    PEQUALNP_PRESET,
    STRICT_PRESET,
    HygienePolicy,
    check_lean_file,
    scan_repo_hygiene,
)
from open_math_kit.lean_ast import (
    audit_declaration,
    audit_declaration_output,
    check_proof_against_statement,
)
from open_math_kit.ledger import (
    LedgerError,
    check_state_file,
    load_ledger,
    render_state_markdown,
    write_state_file,
)
from open_math_kit.zenodo import build_deterministic_zip, verify_zip_manifest

_PRESETS = {
    "default": HygienePolicy(),
    "strict": STRICT_PRESET,
    "pequalnp": PEQUALNP_PRESET,
    "lefttosolve": LEFTTOSOLVE_PRESET,
}


def _cmd_check_axioms(args: argparse.Namespace) -> int:
    text = Path(args.input).read_text(encoding="utf-8") if args.input != "-" else sys.stdin.read()
    allowed = set(STANDARD_AXIOMS) if not args.allow else set(args.allow)
    res = check_axiom_set(text, theorem=args.theorem, allowed=allowed)
    print(
        json.dumps(
            {
                "theorem": res.theorem,
                "ok": res.ok,
                "axioms": sorted(res.axioms),
                "disallowed": sorted(res.disallowed),
                "reason": res.reason,
            },
            indent=2,
        )
    )
    return 0 if res.ok else 1


def _cmd_check_hygiene(args: argparse.Namespace) -> int:
    policy = _PRESETS[args.preset]
    all_ok = True
    for file_str in args.files:
        report = check_lean_file(Path(file_str), policy=policy)
        if not report.ok:
            all_ok = False
        for finding in report.findings:
            loc = f":{finding.line}" if finding.line is not None else ""
            print(f"{finding.path or file_str}{loc}: [{finding.rule}] {finding.message}")
    if all_ok:
        print(f"OK: {len(args.files)} file(s) passed hygiene preset '{args.preset}'")
    return 0 if all_ok else 1


def _cmd_scan_repo(args: argparse.Namespace) -> int:
    report = scan_repo_hygiene(Path(args.root))
    for finding in report.findings:
        loc = f":{finding.line}" if finding.line is not None else ""
        print(f"{finding.path}{loc}: [{finding.rule}] {finding.message}")
    if report.ok:
        print(f"OK: clean repository hygiene ({report.lines_checked} lines scanned)")
    return 0 if report.ok else 1


def _cmd_select_node(args: argparse.Namespace) -> int:
    if args.status_json:
        nodes = parse_clab_status(Path(args.status_json).read_text(encoding="utf-8"))
    else:
        nodes = [detect_local_node()]
    reqs = JobRequirements(
        min_cpus=args.cpus,
        min_ram_gb=args.ram,
        estimated_sec=args.est,
        wall_margin_sec=args.margin,
        required_capabilities=frozenset(args.cap or ()),
        prefer_gpu=args.prefer_gpu,
        require_gpu=args.require_gpu,
    )
    picked = select_node(nodes, reqs)
    if picked is None:
        print("No feasible node found", file=sys.stderr)
        return 1
    print(
        json.dumps(
            {
                "name": picked.name,
                "free_cpus": picked.free_cpus,
                "free_ram_gb": picked.free_ram_gb,
                "wall_remaining_sec": picked.wall_remaining_sec,
                "gpus": picked.gpus,
                "capabilities": sorted(picked.capabilities),
            },
            indent=2,
        )
    )
    return 0


def _cmd_pack_zenodo(args: argparse.Namespace) -> int:
    src_dir = Path(args.source_dir).resolve()
    entries = {
        p.relative_to(src_dir).as_posix(): p
        for p in sorted(src_dir.rglob("*"))
        if p.is_file()
    }
    zpath, digest, manifest = build_deterministic_zip(
        entries,
        Path(args.output),
        root_prefix=args.prefix,
    )
    print(json.dumps({"zip": str(zpath), "sha256": digest, "files": len(manifest)}, indent=2))
    return 0


def _cmd_verify_zip(args: argparse.Namespace) -> int:
    res = verify_zip_manifest(Path(args.zip_path))
    print(
        json.dumps(
            {
                "ok": res.ok,
                "checked_files": res.checked_files,
                "missing_files": list(res.missing_files),
                "extra_files": list(res.extra_files),
                "mismatched_files": list(res.mismatched_files),
                "error": res.error,
            },
            indent=2,
        )
    )
    return 0 if res.ok else 1


def _cmd_audit_decl(args: argparse.Namespace) -> int:
    allowed = set(STANDARD_AXIOMS) if not args.allow else set(args.allow)
    forbidden_deps = tuple(args.forbid_dep or ())

    if args.from_json is not None:
        raw = (
            sys.stdin.read()
            if args.from_json == "-"
            else Path(args.from_json).read_text(encoding="utf-8")
        )
        res = audit_declaration_output(
            raw,
            nonce=args.nonce,
            expected_name=args.decl,
            expected_type=args.expected_type,
            strict_type_match=args.strict_type_match,
            allowed_axioms=allowed,
            require_theorem=args.require_theorem,
            forbidden_deps=forbidden_deps,
        )
    else:
        if not args.decl:
            print("error: --decl is required when auditing a Lean file or module", file=sys.stderr)
            return 2
        if args.file and args.module:
            print("error: specify only one of --file or --module", file=sys.stderr)
            return 2
        if not args.file and not args.module:
            print("error: specify --file, --module, or --from-json", file=sys.stderr)
            return 2

        mode = "module" if args.module else "file"
        target = args.module if args.module else args.file
        res = audit_declaration(
            target,
            args.decl,
            mode=mode,
            project_root=Path(args.project_root) if args.project_root else None,
            expected_type=args.expected_type,
            strict_type_match=args.strict_type_match,
            allowed_axioms=allowed,
            require_theorem=args.require_theorem,
            forbidden_deps=forbidden_deps,
            audit_script=Path(args.audit_script) if args.audit_script else None,
            lake_bin=args.lake_bin,
            lean_bin=args.lean_bin,
            use_lake_env=not args.no_lake_env,
            timeout_sec=args.timeout,
            search_paths=tuple(args.path or ()),
            trusted_paths=tuple(args.trusted_path or ()),
            holes=tuple(args.hole or ()),
        )

    print(json.dumps(res.to_dict(), indent=2))
    return 0 if res.ok else 1


def _cmd_check_proof(args: argparse.Namespace) -> int:
    allowed = set(STANDARD_AXIOMS) if not args.allow else set(args.allow)
    res = check_proof_against_statement(
        Path(args.statement),
        Path(args.proof),
        args.decl,
        holes=tuple(args.hole or ()),
        allowed_axioms=allowed,
        project_root=Path(args.project_root) if args.project_root else None,
        search_paths=tuple(args.path or ()),
        trusted_paths=tuple(args.trusted_path or ()),
        audit_script=Path(args.audit_script) if args.audit_script else None,
        lake_bin=args.lake_bin,
        lean_bin=args.lean_bin,
        use_lake_env=not args.no_lake_env,
        timeout_sec=args.timeout,
    )
    print(json.dumps(res.to_dict(), indent=2))
    return 0 if res.ok else 1


def _add_lean_run_options(p: argparse.ArgumentParser) -> None:
    """Options shared by commands that compile and audit Lean code."""
    p.add_argument("--project-root", default=None, help="Lean project root directory (for 'lake env')")
    p.add_argument(
        "--path",
        action="append",
        help="Extra .olean search directory; its modules are kernel-replayed (repeatable)",
    )
    p.add_argument(
        "--trusted-path",
        action="append",
        help="Directory of prebuilt, trusted .oleans (e.g. a read-only Mathlib build); "
        "its modules are not replayed (repeatable)",
    )
    p.add_argument("--audit-script", default=None, help="Override path to AuditDecl.lean")
    p.add_argument("--lake-bin", default=None, help="Override lake executable")
    p.add_argument("--lean-bin", default=None, help="Override lean executable")
    p.add_argument("--no-lake-env", action="store_true", help="Invoke lean directly without 'lake env'")
    p.add_argument("--timeout", type=float, default=600.0, help="Timeout per Lean process, in seconds")


def _cmd_render_state(args: argparse.Namespace) -> int:
    source = Path(args.source)
    try:
        if args.check:
            if args.output == "-":
                print("error: --check requires a file path for --output, not '-'", file=sys.stderr)
                return 2
            res = check_state_file(
                source,
                Path(args.output),
                title=args.title,
                source_label=args.source_label,
            )
            if not res.ok:
                print(res.reason, file=sys.stderr)
                if res.diff:
                    print(res.diff, file=sys.stderr, end="")
                return 1
            print(f"OK: {res.path} is up to date")
            return 0

        if args.output == "-":
            records = load_ledger(source)
            label = args.source_label if args.source_label is not None else source.name
            sys.stdout.write(render_state_markdown(records, title=args.title, source_label=label))
            return 0

        out_path = write_state_file(
            source,
            Path(args.output),
            title=args.title,
            source_label=args.source_label,
        )
        print(f"Wrote {out_path}")
        return 0
    except LedgerError as exc:
        print(f"Ledger error: {exc}", file=sys.stderr)
        return 1


def _cmd_prove_3col(args: argparse.Namespace) -> int:
    data = json.loads(Path(args.input).read_text(encoding="utf-8"))
    edges = [(int(u), int(v)) for u, v in (data["edges"] if isinstance(data, dict) else data)]
    n = int(data["n"]) if isinstance(data, dict) and "n" in data else None
    cert = solve_3col_unsat(edges, n_vertices=n, max_nodes=args.max_nodes, top_edges=args.top_edges)
    if cert is None:
        print("Graph is 3-colorable or exceeded node budget", file=sys.stderr)
        return 1
    lean = render_3col_unsat_lean(args.theorem, edges, cert)
    if args.output == "-":
        sys.stdout.write(lean)
    else:
        Path(args.output).write_text(lean, encoding="utf-8")
        print(json.dumps({"theorem": args.theorem, "nodes": cert.nodes, "output": args.output}, indent=2))
    return 0


def _cmd_prove_walks(args: argparse.Namespace) -> int:
    data = json.loads(Path(args.input).read_text(encoding="utf-8"))
    adj = [[int(v) for v in row] for row in data["adj"]]
    p0, q0 = int(data["p0"]), int(data["q0"])
    yes = solve_disjoint_walks_yes(adj, p0, q0)
    if yes is not None:
        lean = render_disjoint_walks_yes_lean(args.theorem, adj, p0, q0, yes)
        kind = "yes"
        meta = yes.to_dict()
    else:
        no = solve_disjoint_walks_no(adj, p0, q0, budget=args.budget)
        if no is None:
            print("Could not decide disjoint walks within budget", file=sys.stderr)
            return 1
        lean = render_disjoint_walks_no_lean(args.theorem, adj, p0, q0, no)
        kind = "no"
        meta = {"nodes": no.nodes}
    if args.output == "-":
        sys.stdout.write(lean)
    else:
        Path(args.output).write_text(lean, encoding="utf-8")
        print(json.dumps({"theorem": args.theorem, "result": kind, "output": args.output, **meta}, indent=2))
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="open-math-kit",
        description="CLI tools for Lean 4 verification hygiene, compute selection, and Zenodo archival.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_ax = sub.add_parser("check-axioms", help="Verify '#print axioms' output with subset semantics")
    p_ax.add_argument("input", nargs="?", default="-", help="Path to output file or '-' for stdin")
    p_ax.add_argument("--theorem", default=None, help="Expected theorem name")
    p_ax.add_argument("--allow", action="append", help="Allowed axiom (repeatable)")
    p_ax.set_defaults(func=_cmd_check_axioms)

    p_hyg = sub.add_parser("check-hygiene", help="Run Lean 4 submission hygiene guard")
    p_hyg.add_argument("files", nargs="+", help="Lean 4 files to check")
    p_hyg.add_argument("--preset", choices=sorted(_PRESETS), default="default")
    p_hyg.set_defaults(func=_cmd_check_hygiene)

    p_scan = sub.add_parser("scan-repo", help="Scan a repository for leaked local paths or tokens")
    p_scan.add_argument("root", nargs="?", default=".", help="Repository root directory")
    p_scan.set_defaults(func=_cmd_scan_repo)

    p_sel = sub.add_parser("select-node", help="Pick a compute node by capabilities and headroom")
    p_sel.add_argument("--status-json", default=None, help="Path to 'clab status --json' file")
    p_sel.add_argument("--cpus", type=int, default=1)
    p_sel.add_argument("--ram", type=float, default=1.0)
    p_sel.add_argument("--est", type=int, default=300)
    p_sel.add_argument("--margin", type=int, default=300)
    p_sel.add_argument("--cap", action="append", help="Required capability (repeatable)")
    p_sel.add_argument("--prefer-gpu", action="store_true")
    p_sel.add_argument("--require-gpu", action="store_true")
    p_sel.set_defaults(func=_cmd_select_node)

    p_pack = sub.add_parser("pack-zenodo", help="Build a deterministic ZIP archive with MANIFEST.json")
    p_pack.add_argument("source_dir", help="Directory of files to bundle")
    p_pack.add_argument("output", help="Output .zip path")
    p_pack.add_argument("--prefix", default="", help="Optional top-level folder prefix in ZIP")
    p_pack.set_defaults(func=_cmd_pack_zenodo)

    p_ver = sub.add_parser("verify-zip", help="Verify a ZIP archive against its MANIFEST.json")
    p_ver.add_argument("zip_path", help="Path to .zip archive")
    p_ver.set_defaults(func=_cmd_verify_zip)

    p_aud = sub.add_parser(
        "audit-decl",
        help="Audit a Lean 4 declaration directly from Lean.Environment JSON",
    )
    p_aud.add_argument(
        "--file",
        default=None,
        help="Lean 4 source file: compiled in one process, then audited with kernel replay in another",
    )
    p_aud.add_argument("--module", default=None, help="Compiled Lean 4 module name to import and audit")
    p_aud.add_argument("--hole", action="append", help="Answer definition to report as a literal (repeatable)")
    p_aud.add_argument(
        "--from-json",
        default=None,
        help="Path to AuditDecl.lean JSON/stdout output (or '-' for stdin)",
    )
    p_aud.add_argument("--decl", default=None, help="Target declaration name")
    p_aud.add_argument("--nonce", default=None, help="Expected nonce prefix when using --from-json")
    p_aud.add_argument("--expected-type", default=None, help="Expected declaration type expression")
    p_aud.add_argument(
        "--strict-type-match",
        action="store_true",
        help="Require exact byte-for-byte match against --expected-type",
    )
    p_aud.add_argument("--allow", action="append", help="Allowed axiom (repeatable)")
    p_aud.add_argument(
        "--require-theorem",
        action="store_true",
        help="Fail unless declaration kind is 'theorem'",
    )
    p_aud.add_argument(
        "--forbid-dep",
        action="append",
        help="Forbidden direct dependency constant name (repeatable)",
    )
    _add_lean_run_options(p_aud)
    p_aud.set_defaults(func=_cmd_audit_decl)

    p_chk = sub.add_parser(
        "check-proof",
        help="Check that a proof file proves exactly a theorem stated in a trusted statement file",
    )
    p_chk.add_argument("--statement", required=True, help="Trusted statement .lean file (may contain sorry)")
    p_chk.add_argument("--proof", required=True, help="Candidate proof .lean file (untrusted)")
    p_chk.add_argument("--decl", required=True, help="Target theorem name")
    p_chk.add_argument(
        "--hole",
        action="append",
        help="Answer definition the proof must fill with a natural-number literal (repeatable)",
    )
    p_chk.add_argument("--allow", action="append", help="Allowed axiom (repeatable)")
    _add_lean_run_options(p_chk)
    p_chk.set_defaults(func=_cmd_check_proof)

    p_state = sub.add_parser(
        "render-state",
        help="Render deterministic STATE.md from structured ledger records (or verify with --check)",
    )
    p_state.add_argument("source", help="Path to ledger .json/.yaml file or directory of record files")
    p_state.add_argument(
        "-o",
        "--output",
        default="STATE.md",
        help="Output Markdown path (default: STATE.md; use '-' for stdout)",
    )
    p_state.add_argument("--title", default="Project State", help="Top-level Markdown heading")
    p_state.add_argument("--source-label", default=None, help="Optional display label for the ledger source")
    p_state.add_argument(
        "--check",
        action="store_true",
        help="Exit 1 with unified diff if output file is missing or stale",
    )
    p_state.set_defaults(func=_cmd_render_state)

    p_c3 = sub.add_parser("prove-3col", help="Emit a standalone pure-kernel Lean 4 3-coloring UNSAT proof")
    p_c3.add_argument("input", help="JSON file with edge list [[u,v], ...] or {\"edges\": ..., \"n\": ...}")
    p_c3.add_argument("--theorem", default="not_three_colorable", help="Lean theorem name")
    p_c3.add_argument("-o", "--output", default="-", help="Output .lean path (default: stdout)")
    p_c3.add_argument("--max-nodes", type=int, default=8000)
    p_c3.add_argument("--top-edges", type=int, default=30)
    p_c3.set_defaults(func=_cmd_prove_3col)

    p_wk = sub.add_parser("prove-walks", help="Emit a standalone pure-kernel Lean 4 proof for disjoint infinite walks")
    p_wk.add_argument("input", help="JSON file {\"adj\": [[...], ...], \"p0\": int, \"q0\": int}")
    p_wk.add_argument("--theorem", default="disjoint_walks_result", help="Lean theorem name")
    p_wk.add_argument("-o", "--output", default="-", help="Output .lean path (default: stdout)")
    p_wk.add_argument("--budget", type=int, default=4000)
    p_wk.set_defaults(func=_cmd_prove_walks)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
