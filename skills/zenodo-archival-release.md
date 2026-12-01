---
name: zenodo-archival-release
description: Package verified formal proofs, generators, and replay logs into byte-reproducible Zenodo archives with SHA-256 manifests, escaped HTML math descriptions, and accurate claim hygiene.
---

# Skill: Zenodo Archival Releases & Claim Hygiene

Archiving verified formal proofs and computational evidence on Zenodo creates a citable, timestamped DOI independent of upstream PR queues. Follow these rules to avoid corrupted releases or inaccurate claims.

## 1. Build Byte-Deterministic Archives

Never zip a live working directory with raw `zip -r` (local timestamps, stray `.DS_Store`/`.pyc` files, and non-deterministic ordering break hash reproducibility). Use `open-math-kit`:

```bash
open-math-kit pack-zenodo ./release-staging ./dist/collection-v1.0.0.zip --prefix collection-v1.0.0
open-math-kit verify-zip ./dist/collection-v1.0.0.zip
```

Every archive includes:
- Fixed UTC timestamps and sorted entries (`0o644` permissions)
- Embedded `MANIFEST.json` with exact byte count and SHA-256 for every file
- Replay evidence (`replay.txt`, Lean/Mathlib pinned commits, axiom check logs)
- Proper `LICENSE`, `NOTICE` (crediting any adapted templates/proofs), and `CITATION.cff`

## 2. Escape Math Inequalities in Zenodo HTML Descriptions

Zenodo renders record descriptions through an HTML sanitizer. Bare inequalities like `0 < τ < 1` or `n < k` can be parsed as malformed HTML tags and silently eaten!

Always pass description HTML through `open_math_kit.escape_zenodo_html_math(...)`, which preserves allowlisted tags (`<p>`, `<code>`, `<ul>`, `<a>`, etc.) while escaping non-tag `<` and `>` into `&lt;` and `&gt;`.

## 3. Versioning & Claim Hygiene

- **New version, not duplicate concept record**: when releasing updated proof collections, create a new version under the existing Zenodo concept DOI rather than minting a competing concept record. Check paginated Zenodo API results (not just page 1) before creating any new deposit.
- **Separate verification tiers honestly**: always distinguish clearly in both metadata and prose between:
  1. **Upstream-merged proofs** (link exact PR + merge commit)
  2. **Newly proved 0-PR theorems** (locally Lean-verified, awaiting upstream merge/unpause)
  3. **Independent Lean 4 verifications** (pre-existing upstream PR already queued; no discovery priority claimed)
- **Verify zero private data** before uploading: run `open-math-kit scan-repo .` on the staging tree first.
