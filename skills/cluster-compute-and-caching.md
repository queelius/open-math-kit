---
name: cluster-compute-and-caching
description: Offload Lean 4 builds and SAT/C++ searches to HPC/Slurm clusters using capability-based node selection, wall-time safety margins, and shared-filesystem-to-local-scratch cache syncing.
---

# Skill: Cluster Compute, Capability Selection & Caching

Never hardcode cluster node hostnames or user-specific `/scratch/...` paths into scripts or agent playbooks. Ephemeral Slurm allocations rotate hostnames and wipe local scratch between jobs.

## 1. Select Nodes by Capability & Headroom (Not Hardcoded Names)

Query your scheduler's live status JSON and select dynamically using `open_math_kit.cluster`:

```bash
open-math-kit select-node \
  --status-json status.json \
  --cpus 8 --ram 16 --est 1800 --margin 600 \
  --cap lean
```

Key scheduling rules:
- **Wall-time margin**: on Slurm-backed workers, a job whose estimated runtime (`--est`) approaches or exceeds `wall_remaining_sec` will sit queued indefinitely. Always reserve a generous margin (`wall_margin_sec >= 300–600s`) and set internal solver/Lean timeouts below your job estimate.
- **Match workload to node capabilities**: route Lean 4 / Mathlib builds to nodes advertising `lean` + high RAM; route C++20 / CaDiCaL SAT portfolios to high-core-count CPU nodes; route neural/embedding jobs to `gpu` nodes.

## 2. Two-Tier Cache Architecture (Shared FS -> Local Scratch)

Do not re-download Mathlib `.olean` caches on every allocation, and do not compile Lean directly over slow network filesystems when local NVMe scratch is available:

1. **Canonical shared cache** (`OPEN_MATH_KIT_SHARED_CACHE` on CephFS / NFS / Lustre): holds `elan`, Lean toolchains, `mathlib` `.olean` archives, and compiled `cadical` binaries.
2. **Fast local scratch** (`OPEN_MATH_KIT_SCRATCH_DIR` or `$SLURM_TMPDIR`): synced idempotently from shared storage at job start via `rsync -a`.

Configure via environment variables rather than editing scripts:
```bash
export OPEN_MATH_KIT_SHARED_CACHE="/shared/math-cache"
export OPEN_MATH_KIT_SCRATCH_DIR="${SLURM_TMPDIR:-/tmp/math-work}"
export ELAN_HOME="$OPEN_MATH_KIT_SHARED_CACHE/elan"
export PATH="$ELAN_HOME/bin:$PATH"
```

## 3. Clean Up Heavy Solver Artifacts

SAT solvers (`cadical --unsat --lrat=true --binary=false`) and Lean builds can generate gigabytes of logs and LRAT proofs quickly:
- Stream or delete raw LRAT certificates and solver logs immediately after extracting the compact witness or verifying UNSAT.
- Pull only small, structured results (JSON certificates, Lean files, TSV summaries) back from remote workers.
- Never run `pkill -f <pattern>` where `<pattern>` matches your own shell command line.
