"""Capability-based compute node selection and portable cache-path resolution.

Zero hardcoded cluster hostnames or user-specific paths:
- Reads live node inventories from ``clab status --json`` (or any compatible
  JSON payload) or falls back to local CPU/RAM detection.
- Selects nodes purely by required capabilities, free CPUs, free RAM, GPU
  preference, and Slurm wall-time margin (``wall_remaining_sec``).
- Resolves shared and local-scratch cache locations from environment variables
  and XDG defaults.
"""

from __future__ import annotations

import json
import os
import platform
import shutil
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Mapping, Sequence


@dataclass(frozen=True)
class NodeInfo:
    """Normalized capacity and capability record for one compute node."""

    name: str
    online: bool
    free_cpus: int
    total_cpus: int
    free_ram_gb: float
    total_ram_gb: float
    wall_remaining_sec: int | None = None
    gpus: int = 0
    capabilities: frozenset[str] = frozenset()
    tags: frozenset[str] = frozenset()
    cluster: str = ""


@dataclass(frozen=True)
class JobRequirements:
    """Resource and capability requirements for a compute job."""

    min_cpus: int = 1
    min_ram_gb: float = 1.0
    estimated_sec: int = 300
    wall_margin_sec: int = 300
    required_capabilities: frozenset[str] = frozenset()
    prefer_gpu: bool = False
    require_gpu: bool = False
    prefer_cpu_only: bool = False
    exclude_nodes: frozenset[str] = frozenset()
    clusters: frozenset[str] = frozenset()


def _count_gpus(val: Any) -> int:
    if isinstance(val, (list, tuple, set)):
        return len(val)
    return _to_int(val, default=0)


def _extract_capabilities(entry: Mapping[str, Any]) -> frozenset[str]:
    caps: set[str] = set()
    raw_caps = entry.get("capabilities") or entry.get("tools") or entry.get("tags") or []
    if isinstance(raw_caps, Mapping):
        for k, v in raw_caps.items():
            if v:
                caps.add(str(k).lower())
    elif isinstance(raw_caps, (list, tuple, set)):
        for item in raw_caps:
            caps.add(str(item).lower())

    cap_block = entry.get("capacity")
    if isinstance(cap_block, Mapping):
        for k in ("lean", "cadical", "gpu", "cuda", "slurm", "python", "gcc", "g++"):
            if cap_block.get(k):
                caps.add(k)
        if _count_gpus(cap_block.get("gpus") or cap_block.get("gpu_count")) > 0:
            caps.add("gpu")

    if _count_gpus(entry.get("gpus") or entry.get("gpu_count")) > 0:
        caps.add("gpu")
    return frozenset(caps)


def _to_float(val: Any, default: float = 0.0) -> float:
    try:
        return float(val)
    except (TypeError, ValueError):
        return default


def _to_int(val: Any, default: int = 0) -> int:
    try:
        return int(val)
    except (TypeError, ValueError):
        return default


def parse_clab_status(payload: str | Mapping[str, Any]) -> list[NodeInfo]:
    """Parse ``clab status --json`` output into normalized ``NodeInfo`` records.

    Accepts either a JSON string or an already-decoded dict. Tolerates both
    list-shaped (``{"nodes": [...]}`` / ``{"workers": [...]}``) and dict-shaped
    (``{"nodes": {"node-a": {...}}}``) schemas.
    """
    data = json.loads(payload) if isinstance(payload, str) else payload
    raw_nodes: list[tuple[str | None, Mapping[str, Any]]] = []

    if isinstance(data, Mapping):
        container = data.get("nodes") or data.get("workers") or data.get("hosts")
        if isinstance(container, Mapping):
            for name, obj in container.items():
                if isinstance(obj, Mapping):
                    raw_nodes.append((str(name), obj))
        elif isinstance(container, list):
            for obj in container:
                if isinstance(obj, Mapping):
                    raw_nodes.append((obj.get("name") or obj.get("id"), obj))
    elif isinstance(data, list):
        for obj in data:
            if isinstance(obj, Mapping):
                raw_nodes.append((obj.get("name") or obj.get("id"), obj))

    parsed: list[NodeInfo] = []
    for fallback_name, entry in raw_nodes:
        name = str(entry.get("name") or entry.get("id") or fallback_name or "unknown")
        cap = entry.get("capacity") if isinstance(entry.get("capacity"), Mapping) else {}
        state = str(entry.get("state") or entry.get("status") or "online").lower()
        drained = bool(entry.get("drained") or entry.get("draining"))
        provisioning_only = bool(entry.get("provisioning_only"))
        online = (
            bool(entry.get("online", state not in {"offline", "down", "drained", "dead"}))
            and not drained
            and not provisioning_only
        )

        total_cpus = _to_int(
            cap.get("total_cpus")
            or cap.get("cpus")
            or entry.get("cpus_total")
            or entry.get("total_cpus")
            or entry.get("cpus"),
            default=0,
        )
        used_cpus = _to_int(cap.get("used_cpus") or entry.get("used_cpus"), default=0)
        free_cpus = _to_int(
            cap.get("free_cpus")
            if "free_cpus" in cap
            else entry.get("free_cpus", max(0, total_cpus - used_cpus)),
            default=max(0, total_cpus - used_cpus),
        )

        total_ram = _to_float(
            cap.get("total_ram_gb")
            or cap.get("ram_gb")
            or entry.get("ram_gb_total")
            or entry.get("total_ram_gb")
            or entry.get("ram_gb"),
            default=0.0,
        )
        used_ram = _to_float(cap.get("used_ram_gb") or entry.get("used_ram_gb"), default=0.0)
        free_ram = _to_float(
            cap.get("free_ram_gb")
            if "free_ram_gb" in cap
            else entry.get("free_ram_gb", max(0.0, total_ram - used_ram)),
            default=max(0.0, total_ram - used_ram),
        )

        wall_raw = (
            cap.get("wall_remaining_sec")
            if "wall_remaining_sec" in cap
            else entry.get("wall_remaining_sec")
        )
        wall_sec = _to_int(wall_raw) if wall_raw is not None else None

        gpus = _count_gpus(
            cap.get("gpus")
            or cap.get("gpu_count")
            or entry.get("gpus")
            or entry.get("gpu_count")
        )
        cluster = str(entry.get("cluster") or "").lower()
        tags_raw = entry.get("tags") or ()
        tag_set = {str(t).lower() for t in tags_raw} if isinstance(tags_raw, (list, tuple, set)) else set()
        if cluster:
            tag_set.add(cluster)
        tags = frozenset(tag_set)

        parsed.append(
            NodeInfo(
                name=name,
                online=online,
                free_cpus=free_cpus,
                total_cpus=total_cpus,
                free_ram_gb=free_ram,
                total_ram_gb=total_ram,
                wall_remaining_sec=wall_sec,
                gpus=gpus,
                capabilities=_extract_capabilities(entry),
                tags=tags,
                cluster=cluster,
            )
        )
    return parsed


def is_node_feasible(node: NodeInfo, reqs: JobRequirements) -> bool:
    """Return True if ``node`` satisfies every hard constraint in ``reqs``."""
    if not node.online:
        return False
    if node.name in reqs.exclude_nodes:
        return False
    if reqs.clusters and node.cluster not in {c.lower() for c in reqs.clusters}:
        return False
    if node.free_cpus < reqs.min_cpus:
        return False
    if node.free_ram_gb < reqs.min_ram_gb:
        return False
    if reqs.require_gpu and node.gpus <= 0:
        return False
    if node.wall_remaining_sec is not None:
        needed_wall = reqs.estimated_sec + reqs.wall_margin_sec
        if node.wall_remaining_sec < needed_wall:
            return False
    required_caps = frozenset(c.lower() for c in reqs.required_capabilities)
    if not required_caps.issubset(node.capabilities | node.tags):
        return False
    return True


def select_node(
    nodes: Sequence[NodeInfo],
    reqs: JobRequirements = JobRequirements(),
) -> NodeInfo | None:
    """Pick the best feasible node by capability and resource headroom.

    Ranking priority (higher is better):
    1. GPU match when ``prefer_gpu=True``
    2. Sufficient wall-time stability (unlimited wall time beats short Slurm windows)
    3. Free CPU headroom
    4. Free RAM headroom
    5. Deterministic tie-breaker on node name
    """
    feasible = [n for n in nodes if is_node_feasible(n, reqs)]
    if not feasible:
        return None

    def score(n: NodeInfo) -> tuple[int, int, int, float, str]:
        if reqs.prefer_gpu:
            gpu_score = 1 if n.gpus > 0 else 0
        elif reqs.prefer_cpu_only:
            gpu_score = 1 if n.gpus == 0 else 0
        else:
            gpu_score = 0
        # Cap wall-time score so infinite/non-Slurm nodes rank cleanly above expiring ones
        wall_score = 10**9 if n.wall_remaining_sec is None else n.wall_remaining_sec
        # Bucket wall time into 10-minute bands so free CPUs dominate among healthy nodes
        wall_healthy = 1 if wall_score >= max(3600, reqs.estimated_sec * 2) else 0
        return (gpu_score, wall_healthy, n.free_cpus, n.free_ram_gb, n.name)

    return max(feasible, key=score)


def detect_local_node() -> NodeInfo:
    """Inspect the current machine as a fallback ``NodeInfo``."""
    cpus = os.cpu_count() or 1
    ram_gb = 4.0
    try:
        pages = os.sysconf("SC_PHYS_PAGES")
        page_size = os.sysconf("SC_PAGE_SIZE")
        if isinstance(pages, int) and isinstance(page_size, int) and pages > 0:
            ram_gb = round((pages * page_size) / (1024**3), 2)
    except (AttributeError, OSError, ValueError):
        pass

    caps: set[str] = {"local"}
    for tool in ("lean", "lake", "cadical", "g++", "python3", "git"):
        if shutil.which(tool):
            caps.add(tool)
    if shutil.which("nvidia-smi"):
        caps.add("gpu")

    return NodeInfo(
        name=platform.node() or "localhost",
        online=True,
        free_cpus=cpus,
        total_cpus=cpus,
        free_ram_gb=ram_gb,
        total_ram_gb=ram_gb,
        wall_remaining_sec=None,
        gpus=1 if "gpu" in caps else 0,
        capabilities=frozenset(caps),
    )


def query_clab_nodes(
    clab_bin: str = "clab",
    timeout_sec: float = 15.0,
) -> list[NodeInfo]:
    """Invoke ``clab status --json`` safely and parse its node inventory."""
    proc = subprocess.run(
        [clab_bin, "status", "--json"],
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=True,
    )
    return parse_clab_status(proc.stdout)


@dataclass(frozen=True)
class CacheConfig:
    """Portable cache path layout resolved strictly from env vars / XDG defaults.

    Separates:
    - ``shared_cache_dir``: persistent network filesystem (e.g., CephFS/NFS/Lustre)
      storing canonical Lean toolchains, Mathlib `.olean` caches, and solver builds.
    - ``local_scratch_dir``: fast node-local NVMe/tmpfs scratch synced from shared
      storage at job startup.
    """

    shared_cache_dir: Path
    local_scratch_dir: Path
    elan_home: Path
    lake_cache_dir: Path

    @classmethod
    def from_env(
        cls,
        env: Mapping[str, str] | None = None,
    ) -> "CacheConfig":
        src = os.environ if env is None else env
        xdg_cache = Path(src.get("XDG_CACHE_HOME", Path.home() / ".cache"))

        shared = Path(
            src.get("OPEN_MATH_KIT_SHARED_CACHE")
            or src.get("OPEN_MATH_KIT_CACHE_DIR")
            or (xdg_cache / "open-math-kit" / "shared")
        )
        scratch = Path(
            src.get("OPEN_MATH_KIT_SCRATCH_DIR")
            or src.get("SLURM_TMPDIR")
            or src.get("TMPDIR")
            or (xdg_cache / "open-math-kit" / "scratch")
        )
        elan = Path(src.get("ELAN_HOME") or (shared / "elan"))
        lake = Path(src.get("OPEN_MATH_KIT_LAKE_CACHE") or (shared / "lake"))
        return cls(
            shared_cache_dir=shared,
            local_scratch_dir=scratch,
            elan_home=elan,
            lake_cache_dir=lake,
        )

    def build_sync_command(self, subdir: str = "") -> list[str]:
        """Return an idempotent ``rsync`` argv vector from shared cache to local scratch."""
        src = (self.shared_cache_dir / subdir) if subdir else self.shared_cache_dir
        dst = (self.local_scratch_dir / subdir) if subdir else self.local_scratch_dir
        return ["rsync", "-a", "--delete", f"{src}/", f"{dst}/"]
