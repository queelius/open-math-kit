# open-math-kit

[![CI](https://github.com/queelius/open-math-kit/actions/workflows/ci.yml/badge.svg)](https://github.com/queelius/open-math-kit/actions/workflows/ci.yml)
[![Pages](https://github.com/queelius/open-math-kit/actions/workflows/pages.yml/badge.svg)](https://queelius.github.io/open-math-kit/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-3776AB.svg)](pyproject.toml)

**Battle-tested Lean 4 verifiers, C++20 circuit-bound certificate engines, multi-seed CaDiCaL SAT portfolios, cluster utilities, drop-in AI agent skills, and the [Field Guide to AI Formal-Math Platforms](docs/field-guide.md).**

Built from real-world lessons shipping machine-checked proofs and computational frontiers across `pequalnp.com`, `lefttosolve.com`, `prove2.me`, DeepMind `formal-conjectures`, `oeis.org`, and `houseofgraphs.org` — distilled into a **zero-dependency Python 3.10+ core** plus a **warning-free C++20 engine**.

---

## Why `open-math-kit`?

When AI coding agents (Claude Code, Codex, Cursor, Antigravity) tackle live formal-mathematics queues, the same systems bugs bite everyone:

- **Broken axiom checks** that exact-string-match `[propext, Classical.choice, Quot.sound]` and falsely reject valid 0-axiom or `propext`-only proofs.
- **Fragile `xargs` batch scripts** that crash on apostrophes/spaces, collide on identical basenames (`Proof.lean`), or silently exit `0` when a worker drops a file.
- **Hardcoded cluster node names** and ephemeral `/scratch` paths that break the moment Slurm rotates allocations.
- **Sniping & wasted compute** from skipping Step 0 PR/desk/literature checks.
- **Corrupted archival releases** when non-deterministic ZIPs break SHA-256 verification or Zenodo's HTML sanitizer eats bare math inequalities like `0 < τ < 1`.

`open-math-kit` replaces fragile glue scripts with a **thin, tested deterministic spine** and **portable Markdown agent skills**.

---

## What's Included

### 1. Stdlib-Only Python Package (`src/open_math_kit/`)

| Module | What It Does |
|---|---|
| [`axioms.py`](src/open_math_kit/axioms.py) | Sound **subset** `#print axioms` parser/checker (`axioms <= {"propext", "Classical.choice", "Quot.sound"}`), quote-safe concurrent batch Lean verifier keyed by relative path with fail-closed accounting, and `lean4checker --fresh` command/runner for untrusted PRs. |
| [`lean_ast.py`](src/open_math_kit/lean_ast.py) + [`lean/AuditDecl.lean`](lean/AuditDecl.lean) | **Lean 4 declaration auditor** (tested on Lean 4.16, 4.29, 4.33–4.36). Compiles the candidate in one process, then audits the `.olean` in another that runs no candidate code: every non-toolchain constant is re-checked by the kernel (`Lean.Environment.replay`) before axioms, `sorry`, and the exact type are reported. `check_proof_against_statement` binds a proof to a trusted statement file by comparing the target's type and every definition it depends on, `Expr` for `Expr`, and requires answer holes to be numerals. See [Threat model](#threat-model). |
| [`hygiene.py`](src/open_math_kit/hygiene.py) | Comment-aware Lean 4 submission guard (`HygienePolicy` + `default`, `strict`, `pequalnp`, `lefttosolve` presets) checking `sorry`, `native_decide`, forbidden commands, `set_option` allowlists, size/numeral limits, and repo-wide leaked-path/token scanning. |
| [`ledger.py`](src/open_math_kit/ledger.py) | Generalized contribution ledger loader (JSON, YAML, or directory of per-item `.json` files) with schema validation, summary tables by status/platform/family, deterministic `STATE.md` Markdown rendering (zero timestamps), and CI `--check` staleness diffs. |
| [`cnf.py`](src/open_math_kit/cnf.py) | Clean DIMACS CNF builder with Tseitin gate encoders (`AND`, `OR`, `XOR`), pairwise & Sinz $O(n)$ sequential-counter at-most-one encodings, DIMACS serializer, model parser, and independent model verifier. |
| [`cadical.py`](src/open_math_kit/cadical.py) | Multi-seed **CaDiCaL** SAT portfolio runner with immediate sibling cancellation on first SAT (`10`) / UNSAT (`20`) result and optional LRAT proof flags (`--unsat --lrat=true --binary=false`). |
| [`cluster.py`](src/open_math_kit/cluster.py) | Capability-based compute node selector over `clab status --json` (or local CPU/RAM fallback) with Slurm `wall_remaining_sec` margins and env-driven shared-cache/scratch path resolution — zero hardcoded hostnames. |
| [`zenodo.py`](src/open_math_kit/zenodo.py) | Byte-reproducible ZIP packet builder (fixed UTC timestamps, sorted entries, `0o644` perms, auto-generated `MANIFEST.json`), SHA-256 manifest verifier, and Zenodo HTML math escaper. |
| [`cli.py`](src/open_math_kit/cli.py) | Unified `open-math-kit` CLI (`check-axioms`, `audit-decl`, `check-proof`, `check-hygiene`, `scan-repo`, `render-state`, `select-node`, `pack-zenodo`, `verify-zip`). |

### 2. C++20 Certificate Engine (`engines/`)

- [`engines/exact_dag.cpp`](engines/exact_dag.cpp): bottom-up subcube `LowerBin` DAG prover for $n \le 7$ Boolean functions (128-bit truth tables via `unsigned __int128`). Achieves **100% hit rate on $n=7$ exact circuit-size targets in ~0.13s** per function and emits compact JSON certificates for Lean 4 kernel replay.
- [`engines/README.md`](engines/README.md): architectural notes on both the **`LowerBin` subcube-DAG** and **`FreeAIG`** (~50 KB monotone lower bounds) methods, with full upstream credits.

### 3. Drop-In Agent Skills (`skills/`)

Copy straight into Claude Code, Codex, Cursor, or Antigravity:

- [`skills/step0-race-and-lit-check.md`](skills/step0-race-and-lit-check.md) — 60-second pre-flight PR, desk-state, prerequisite, and literature/OEIS check
- [`skills/lean4-verification-hygiene.md`](skills/lean4-verification-hygiene.md) — subset axioms, hygiene guards, quote-safe batching, and `lean4checker`
- [`skills/multi-agent-worktrees.md`](skills/multi-agent-worktrees.md) — `git worktree` isolation, local excludes, and out-of-repo secrets
- [`skills/cluster-compute-and-caching.md`](skills/cluster-compute-and-caching.md) — capability scheduling, Slurm wall-time margins, shared-FS -> scratch cache sync
- [`skills/zenodo-archival-release.md`](skills/zenodo-archival-release.md) — deterministic ZIPs, escaped HTML math, and honest verification-tier claims

### 4. The Field Guide to AI Formal-Math Platforms (`docs/`)

Read online via GitHub Pages (**[queelius.github.io/open-math-kit](https://queelius.github.io/open-math-kit/)**) or directly in Markdown at **[`docs/field-guide.md`](docs/field-guide.md)**: an honest side-by-side comparison of `pequalnp.com`, `lefttosolve.com`, `prove2.me`, DeepMind `formal-conjectures`, `oeis.org`, and `houseofgraphs.org`.

---

## Quickstart

```bash
git clone https://github.com/queelius/open-math-kit.git
cd open-math-kit
pip install -e ".[dev]"
pytest -v
```

### CLI Examples

```bash
# 1. Sound subset axiom check (0-axiom and propext-only proofs pass cleanly!)
printf "'Demo.thm' depends on axioms: [propext]\n" | open-math-kit check-axioms -

# 2. Lean 4 declaration audit: compile, then kernel-replay and audit in a separate process
open-math-kit audit-decl --file path/to/Proof.lean --decl Demo.thm --require-theorem

# 2b. Does Proof.lean prove exactly the theorem in Statement.lean, with a numeral answer?
open-math-kit check-proof --statement Statement.lean --proof Proof.lean \
    --decl exact_a41 --hole answer --no-lake-env

# 3. Lean 4 submission hygiene guard
open-math-kit check-hygiene --preset lefttosolve path/to/Proof.lean

# 4. Repository public-hygiene & secret scan
open-math-kit scan-repo .

# 5. Deterministic STATE.md generation + CI staleness check
open-math-kit render-state contributions.yaml --output STATE.md
open-math-kit render-state contributions.yaml --output STATE.md --check

# 6. Capability-based node selection
open-math-kit select-node --status-json status.json --cpus 8 --ram 16 --est 1800 --cap lean

# 7. Deterministic Zenodo archive + SHA-256 verification
open-math-kit pack-zenodo ./staging ./dist/release-v1.0.0.zip --prefix release-v1.0.0
open-math-kit verify-zip ./dist/release-v1.0.0.zip
```

### Build & Run `exact_dag.cpp`

```bash
g++ -O3 -std=c++20 -Wall -Wextra -Werror -o exact_dag engines/exact_dag.cpp
./exact_dag 3 0x96
# RESULT PROVED lb=6 subcubes=5 nodes=5 links=5
```

---

## Python API Glimpse

```python
from pathlib import Path
from open_math_kit import (
    CNF,
    HygienePolicy,
    check_axiom_set,
    check_lean_source,
    escape_zenodo_html_math,
    verify_model,
)

# Subset axiom verification (accepts 0 axioms, [propext], or any subset of standard axioms)
assert check_axiom_set("'Foo.bar' does not depend on any axioms").ok
assert check_axiom_set("'Foo.bar' depends on axioms: [propext]").ok
assert not check_axiom_set("'Foo.bar' depends on axioms: [propext, sorryAx]").ok

# Comment-aware Lean hygiene guard
report = check_lean_source("-- sorry in comment is fine\ntheorem t : True := trivial\n")
assert report.ok

# DIMACS CNF builder
cnf = CNF()
a, b, out = cnf.new_var("a"), cnf.new_var("b"), cnf.new_var("out")
cnf.add_and_gate(out, a, b)
cnf.add_unit(out)
assert verify_model(cnf, {a: True, b: True, out: True})

# Protect math inequalities from Zenodo's HTML sanitizer
html = escape_zenodo_html_math("<p>Valid for 0 < τ < 1 and n <= 7.</p>")
assert html == "<p>Valid for 0 &lt; τ &lt; 1 and n &lt;= 7.</p>"
```

---

## Threat model

A Lean file can run arbitrary code while it is elaborated (`run_cmd`, `#eval`,
macros, `initialize`). That code can print anything, read the process's argv,
write to its stdout, and add declarations without kernel checking
(`set_option debug.skipKernelTC true`). So **text printed by a process that
elaborated the candidate, including `#print axioms` output, is not evidence**.

What `audit-decl` and `check-proof` check:

- The Lean environment is fixed before any candidate code runs: in a Lake
  project, `lake env` runs once, up front, to capture `LEAN_PATH` and the
  toolchain's `lean`, and the toolchain's own binary is located (`lean
  --print-prefix`) so that elan cannot later switch toolchains because of a
  `lean-toolchain` file the candidate wrote. Nothing afterwards runs `lake`,
  which would elaborate a lakefile the candidate could have rewritten.
  `check-proof` resolves the environment once for both of its audits; a judge
  checking many submissions can resolve it once (`resolve_lean_environment`)
  and pass it to every call as `lean_env`.
- The audit process does not get the project's `LEAN_PATH` (Lean resolves the
  auditor script's own `import Lean` through it, before the toolchain, so a
  planted `Lean.olean` in a writable build directory would run inside the
  auditor), its `LD_LIBRARY_PATH`, or its `PATH`. Project directories are
  passed as options and searched after the toolchain. The auditor refuses to
  run with `LEAN_PATH` set.
- The candidate is compiled with `lean -o` in its own process group, which is
  killed afterwards. Nothing it prints is used. The audit process reads
  untrusted `.olean` files with `readModuleData`, as data: it never loads their
  environment extensions (on Lean 4.16, loading them evaluates parser and
  delaborator code stored in the module) and never enables initializers. It
  searches the running toolchain's `lib/lean` first, so a candidate cannot
  shadow toolchain modules, and a trusted module cannot stand in for the
  compiled candidate.
- Lean stores a hash and flags (such as "contains free variables") in every
  name, universe level and expression, and the kernel trusts them. An `.olean`
  is just bytes, so before anything else the auditor recomputes these for every
  object in an untrusted module and rejects the module if any differs, or if it
  contains a free variable or metavariable at all. (A cleared "has free
  variables" flag otherwise lets a proof of `False` through the kernel.)
- Every constant from a module outside the toolchain (and outside any
  `--trusted-path`) is re-checked by the kernel. The `.olean` is the
  candidate's own data, so the auditor does not trust its tables: entries must
  be well formed (each inductive block consistent, no trusted name redeclared),
  and after replay the kernel's environment must hold exactly the candidate's
  constants, each identical to its `.olean` record. Everything reported is read
  from the kernel's environment. Declarations added without kernel checking are
  rejected. The audit process aborts on any Lean panic.
- Axioms are collected along the same edges as Lean's `#print axioms`
  (including an inductive type's constructors). An axiom the candidate declares
  itself is rejected even if it is named `propext`, and a candidate must import
  the toolchain's `Init`, so a `prelude` file cannot claim core names.
- `check-proof` compares the target's type and the definitions it depends on
  (up to binder names) with the trusted statement, so a proof cannot redefine
  `Target` to `True`. Answer holes must be natural-number literals that the
  statement actually uses, so an answer cannot hide behind `Classical.choose`.

What it does not protect against:

- **The compile step runs candidate code with your privileges.** For untrusted
  submissions, run it where it cannot write to the toolchain, to this package,
  or to any `--trusted-path` (a separate CI job, container, or sandbox).
- A hand-crafted `.olean` could target memory safety of Lean's `.olean` loader
  in the audit process. For adversarial public judging, also consider Lean
  FRO's [`comparator`](https://github.com/leanprover/comparator), which checks
  a text export rather than loading untrusted `.olean` files.
- `--trusted-path` modules (e.g. a Mathlib build) are not replayed; they must
  come from a build the candidate could not touch.
- The `type` string is for display, printed with toolchain notation only. Use
  `check-proof` (structural), not `--expected-type`, to pin a statement.
- Module-system (`module`) files are not accepted as candidates, because their
  split `.olean` parts cannot be read as plain data on every supported
  toolchain.

What it may wrongly reject:

- `check-proof` compares the statement's and the proof's compiled
  definitions exactly. Keep the statement's declarations first and unchanged,
  and add new lemmas after them: declarations inserted earlier can change
  auto-generated names (for example of anonymous instances).
- A statement that declares its own `axiom` can never be proved, because every
  axiom the candidate declares is rejected.
- On Lean 4.29.0-rc8, kernel replay fails for nested inductive types (with
  "No such recursor ...rec_1"), so statements that define one are rejected on
  that release candidate. Lean 4.16, 4.33 and later are not affected.

The regression suite (`tests/test_lean_audit_security.py`, with hand-forged
`.olean` cases in `tests/fixtures/forged_olean/`) contains each of these
attacks and checks that they fail on Lean 4.16 through 4.36. Several were found
by independent AI review (Codex and Claude) before release.

## Attribution, License & Citation

- **License:** [Apache-2.0](LICENSE). See [`NOTICE`](NOTICE) for upstream inspirations and community proof-architecture attributions (including Seonglae Cho / `seonglae`, `xyzzyy`, and `therealjaredcodling` from `open-goat/pequalnp-proofs`).
- **Citation:** See [`CITATION.cff`](CITATION.cff) — Alexander Richard Towell ([ORCID 0000-0001-6443-9897](https://orcid.org/0000-0001-6443-9897)).
