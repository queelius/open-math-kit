"""Command-line interface for open-math-kit."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Sequence

from open_math_kit.axioms import STANDARD_AXIOMS, check_axiom_set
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

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(main())
