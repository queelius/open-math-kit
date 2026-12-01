"""Tests for cluster node selection, Zenodo archival tools, and CLI commands."""

from __future__ import annotations

import json
import zipfile
from pathlib import Path

from open_math_kit.cli import main as cli_main
from open_math_kit.cluster import (
    CacheConfig,
    JobRequirements,
    detect_local_node,
    parse_clab_status,
    select_node,
)
from open_math_kit.zenodo import (
    build_deterministic_zip,
    escape_zenodo_html_math,
    verify_zip_manifest,
)


def test_cluster_capability_selection_and_wall_margin() -> None:
    payload = {
        "nodes": {
            "worker-expiring": {
                "online": True,
                "capacity": {
                    "total_cpus": 64,
                    "free_cpus": 60,
                    "total_ram_gb": 128,
                    "free_ram_gb": 120,
                    "wall_remaining_sec": 400,  # too short for est=300 + margin=300
                    "lean": True,
                },
            },
            "worker-sat": {
                "online": True,
                "capacity": {
                    "total_cpus": 48,
                    "free_cpus": 40,
                    "total_ram_gb": 96,
                    "free_ram_gb": 80,
                    "wall_remaining_sec": 7200,
                    "cadical": True,
                },
            },
            "worker-lean": {
                "online": True,
                "capacity": {
                    "total_cpus": 32,
                    "free_cpus": 24,
                    "total_ram_gb": 128,
                    "free_ram_gb": 96,
                    "wall_remaining_sec": 7200,
                    "lean": True,
                },
            },
        }
    }
    nodes = parse_clab_status(payload)
    assert len(nodes) == 3

    # Lean job skips worker-expiring (insufficient wall margin) and worker-sat (no lean cap)
    picked_lean = select_node(
        nodes,
        JobRequirements(
            min_cpus=8,
            min_ram_gb=16,
            estimated_sec=300,
            wall_margin_sec=300,
            required_capabilities=frozenset({"lean"}),
        ),
    )
    assert picked_lean is not None
    assert picked_lean.name == "worker-lean"

    # Generic CPU job picks worker-sat (most free CPUs among healthy wall-time nodes)
    picked_cpu = select_node(
        nodes,
        JobRequirements(min_cpus=16, min_ram_gb=32, estimated_sec=300, wall_margin_sec=300),
    )
    assert picked_cpu is not None
    assert picked_cpu.name == "worker-sat"


def test_cluster_cache_config_from_env(tmp_path: Path) -> None:
    env = {
        "OPEN_MATH_KIT_SHARED_CACHE": str(tmp_path / "shared"),
        "OPEN_MATH_KIT_SCRATCH_DIR": str(tmp_path / "scratch"),
    }
    cfg = CacheConfig.from_env(env)
    assert cfg.shared_cache_dir == tmp_path / "shared"
    assert cfg.local_scratch_dir == tmp_path / "scratch"
    assert cfg.elan_home == tmp_path / "shared" / "elan"
    cmd = cfg.build_sync_command("mathlib")
    assert cmd[:3] == ["rsync", "-a", "--delete"]
    assert detect_local_node().total_cpus >= 1


def test_zenodo_deterministic_zip_and_manifest_verification(tmp_path: Path) -> None:
    entries_a = {
        "b.txt": b"beta\n",
        "a/one.lean": b"theorem one : True := trivial\n",
    }
    entries_b = {
        "a/one.lean": b"theorem one : True := trivial\n",
        "b.txt": b"beta\n",
    }

    z1, sha1, manifest1 = build_deterministic_zip(
        entries_a, tmp_path / "r1.zip", root_prefix="bundle-v1"
    )
    z2, sha2, manifest2 = build_deterministic_zip(
        entries_b, tmp_path / "r2.zip", root_prefix="bundle-v1"
    )
    assert sha1 == sha2
    assert manifest1 == manifest2
    assert z1.read_bytes() == z2.read_bytes()

    ver = verify_zip_manifest(z1)
    assert ver.ok
    assert ver.checked_files == 2

    # Tamper with one file and verify manifest checker catches it
    tampered = tmp_path / "tampered.zip"
    with zipfile.ZipFile(z1, "r") as zin, zipfile.ZipFile(tampered, "w") as zout:
        for info in zin.infolist():
            data = zin.read(info.filename)
            if info.filename.endswith("b.txt"):
                data = b"corrupted\n"
            zout.writestr(info, data)
    ver_bad = verify_zip_manifest(tampered)
    assert not ver_bad.ok
    assert ver_bad.mismatched_files == ("b.txt",)


def test_zenodo_html_math_escaper() -> None:
    raw = (
        '<p>For 0 < τ < 1 and n <= 7, see <a href="https://example.org">notes</a> '
        "and <code>x < y && y > 0</code> (also <tau> is not HTML).</p>"
    )
    escaped = escape_zenodo_html_math(raw)
    assert escaped.startswith("<p>For 0 &lt; τ &lt; 1 and n &lt;= 7, ")
    assert '<a href="https://example.org">notes</a>' in escaped
    assert "<code>x &lt; y && y &gt; 0</code>" in escaped
    assert "&lt;tau&gt;" in escaped
    assert escaped.endswith("</p>")


def test_cli_end_to_end(tmp_path: Path, capsys) -> None:
    ax_file = tmp_path / "ax.txt"
    ax_file.write_text("'Demo.ok' depends on axioms: [propext]\n", encoding="utf-8")
    assert cli_main(["check-axioms", str(ax_file)]) == 0
    out = json.loads(capsys.readouterr().out)
    assert out["ok"] is True

    lean_file = tmp_path / "Proof.lean"
    lean_file.write_text("theorem Demo.ok : True := trivial\n", encoding="utf-8")
    assert cli_main(["check-hygiene", "--preset", "default", str(lean_file)]) == 0
    capsys.readouterr()

    staging = tmp_path / "staging"
    staging.mkdir()
    (staging / "README.md").write_text("# Test\n", encoding="utf-8")
    zout = tmp_path / "out.zip"
    assert cli_main(["pack-zenodo", str(staging), str(zout), "--prefix", "v1"]) == 0
    capsys.readouterr()
    assert cli_main(["verify-zip", str(zout)]) == 0
    ver_out = json.loads(capsys.readouterr().out)
    assert ver_out["ok"] is True
