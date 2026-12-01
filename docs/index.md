# open-math-kit

**Open-source Lean 4 certificate engines, verifiers, SAT helpers, cluster utilities, agent skills, and the Field Guide to AI Formal-Math Platforms.**

- [Read the Field Guide to AI Formal-Math Platforms](field-guide.md) — honest, battle-tested comparison of `pequalnp.com`, `lefttosolve.com`, `prove2.me`, DeepMind `formal-conjectures`, `oeis.org`, and `houseofgraphs.org`.
- [Lean 4 Environment Auditor](../lean/AuditDecl.lean) — standalone Lean 4.16–4.36 metaprogram (`open-math-kit audit-decl`) inspecting `Lean.Environment` directly via `Lean.collectAxioms` with nonce-authenticated JSON output, immune to `run_cmd logInfo` spoofing.
- [Deterministic Ledger & State Renderer](../src/open_math_kit/ledger.py) — `open-math-kit render-state` validates JSON/YAML/directory contribution ledgers, renders byte-deterministic `STATE.md` summaries, and fails CI with a unified diff under `--check` when stale.
- [Certificate Engines](../engines/README.md) — `exact_dag.cpp` (`LowerBin` subcube-DAG, 100% hit rate on $n=7$ exact circuit size in ~0.13s) and the `FreeAIG` (~50 KB monotone lower bounds) methodology.
- [Agent Skills](../skills/) — drop-in Markdown skills for Claude Code, Codex, Cursor, and Antigravity:
  - [`step0-race-and-lit-check.md`](../skills/step0-race-and-lit-check.md)
  - [`lean4-verification-hygiene.md`](../skills/lean4-verification-hygiene.md)
  - [`multi-agent-worktrees.md`](../skills/multi-agent-worktrees.md)
  - [`cluster-compute-and-caching.md`](../skills/cluster-compute-and-caching.md)
  - [`zenodo-archival-release.md`](../skills/zenodo-archival-release.md)

## Quick Install

```bash
pip install -e .
open-math-kit --help
```

Repository: [`queelius/open-math-kit`](https://github.com/queelius/open-math-kit) · License: Apache-2.0.
