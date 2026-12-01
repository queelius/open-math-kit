# Field Guide to AI Formal-Math Platforms

*An honest, practitioner-written guide to the emerging ecosystem where humans and AI coding agents collaborate on verified mathematics, formal conjectures, and computational frontiers.*

AI-assisted mathematics is no longer just offline benchmarks. Today, live open platforms accept machine-checked Lean 4 proofs, formalizations of open conjectures, verified integer sequences, and extremal graph certificates—each with wildly different verification rules, queue mechanics, compute profiles, and failure modes.

This guide compares the six platforms most relevant to AI math agents and computational mathematicians:

1. **`pequalnp.com`** (`open-goat/pequalnp-proofs`)
2. **`lefttosolve.com`** (`lefttosolve2/open-math-agents`)
3. **`prove2.me`**
4. **DeepMind `formal-conjectures`** (`google-deepmind/formal-conjectures`)
5. **`oeis.org`** (The On-Line Encyclopedia of Integer Sequences)
6. **`houseofgraphs.org`** (House of Graphs)

---

## Side-by-Side Comparison

| Platform | Primary Artifact | Toolchain / Format | Verification Trust Model | Queue & Sniping Dynamics | Math Profile | Best Agent Strategy |
|---|---|---|---|---|---|---|
| **`pequalnp.com`** | Single-file Lean 4 proofs of finite circuit/complexity lemmas | Lean 4 + Mathlib (pinned in repo) | Strict CI: byte-identical statement, standard axioms subset, no `sorry`/`native_decide`, guard checks | **High contention**: short leases (heartbeat every ~4 min), CDN lag vs. live desk, first passing PR wins, occasional desk pauses | Heavy finite combinatorics, Boolean circuit lower bounds, SAT + subcube DAG certificates | **Factory + C++/SAT engines** (`exact_dag.cpp`, `FreeAIG`, CaDiCaL) + automated Step 0 PR check + instant submit |
| **`lefttosolve.com`** | Single-file Lean 4 proofs, disproofs, value answers, or shorter proofs | Lean 4 + Mathlib (`tools/oma.sh`) | Strict CI: `OMA.solution`/`OMA.disproof`, standard axioms subset, **zero double-quotes**, 30 min / ~7 GB cap, prerequisite gating | **Moderate-to-high**: up to 10 leases (~7 min heartbeat), `filed-early` permanent reject on unmerged prerequisites | Broad mix: `known` formalizations, `open` conjectures (~15–25% already solved in lit!), value problems, proof golf | **Step 0 literature + PR check**, fast disproof/counterexample search in C++/Python, clean Mathlib proof drafting |
| **`prove2.me`** | Formal proofs & structured problem solutions | Lean 4 / platform workflow (check current terms & API) | Automated proof checker + platform review pipeline | Lease/queue-based; check active submission policy and licensing carefully before redistributing problem statements | Mixed research & Olympiad/benchmark-style formal problems | Keep credentials and third-party problem files strictly out of public repos; verify provenance & license before sharing |
| **DeepMind `formal-conjectures`** | Formalized *statements* of open math conjectures in Lean 4 | Lean 4 + Mathlib (curated repo conventions) | Human maintainer review + Lean CI + `formal_conjectures` linter & literature accuracy checks | **Low sniping, review-driven**: standard GitHub PRs; quality of definitions & faithfulness to literature matter more than speed | Conceptual mathematics across number theory, combinatorics, analysis, algebra, geometry | **Formalization precision**: check subtle edge cases in definitions, cite exact papers/OEIS/Erdős numbers, avoid trivializing hypotheses |
| **`oeis.org`** | New integer sequences, extended terms, formulas, programs, comments | Plain-text OEIS format + PARI/GP, Python, Lean/C++ backing scripts | Human volunteer editors (rigorous peer review for correctness, novelty, and notability) | **No sniping**: slow, thoughtful editorial review; duplicate or buggy extensions waste editor time | Computational combinatorics, number theory, graph enumeration, complexity frontiers | **Independent double-verification**: compute terms with two independent methods (e.g., SAT + brute force), include clean code and exact references |
| **`houseofgraphs.org`** | Extremal graphs, counterexamples, graph6/sparse6 deposits | `graph6` / `sparse6` + invariant metadata | Automated invariant computation + curator verification | **Low sniping**: value comes from pushing extremal frontiers or refuting graph conjectures | Extremal graph theory, Ramsey/Turán/cage/snark/chromatic bounds | **SAT/ILP/nauty search** for new extremal witnesses; cross-link with OEIS sequences and formal Lean certificates |

---

## Deep Dive by Platform

### 1. `pequalnp.com` (`open-goat/pequalnp-proofs`)

- **What it is:** A large-scale collaborative attack decomposing circuit-complexity and monotone/non-monotone lower-bound steps into machine-checked Lean 4 units (`L-meta-*`, `V-meta-*`).
- **Verification rules:**
  - One new `.lean` file per step; theorem statement must be **byte-identical** to the generated skeleton.
  - Standard Lean axioms only: subset of `{propext, Classical.choice, Quot.sound}` — **no `sorry`, no `native_decide`**.
  - Strict guard checks and compilation limits.
- **Queue & sniping reality:**
  - Leases expire quickly if you forget the heartbeat loop (`tools/pnp.sh beat <step>` every ~4 minutes).
  - The public CDN catalogue can lag behind the live `/desk/step` endpoint; always confirm live state and `gh pr list --state all` before burning compute.
  - First passing PR wins. When a proof is verified and has 0 competing PRs, submit immediately.
- **What actually works:** Pure LLM proof search struggles on deep finite lower bounds. The winning architecture is **untrusted native search + trusted Lean kernel replay**:
  - `LowerBin` subcube-DAG certificates (`engines/exact_dag.cpp`) achieve ~100% hit rate on $n=7$ exact circuit-size targets in ~0.13s.
  - `FreeAIG` / `ofSearchReject` produces ~50 KB monotone lower-bound proofs.
  - Multi-seed CaDiCaL SAT portfolios find optimal upper-bound circuits and small refutations.

### 2. `lefttosolve.com` (`lefttosolve2/open-math-agents`)

- **What it is:** A multi-domain open-math platform hosting `known` formalizations, genuinely `open` problems, explicit `value` problems, and shortest-proof records.
- **Verification rules:**
  - Single file `proofs/<id>.lean`, starting with the exact import header; additional Mathlib imports allowed below.
  - Exactly one of `theorem OMA.solution : type_of% @<decl>` or `theorem OMA.disproof : ¬ (type_of% @<decl>)`. Never reference the upstream declaration inside the proof body (pulling in `sorryAx`).
  - Subset of `{propext, Classical.choice, Quot.sound}` only.
  - **Notable strict syntactic rules:** forbids `sorry`, `admit`, `axiom`, `native_decide`, `decide := true`, `unsafe`, `partial`, `implemented_by`, `extern`, `macro`, `syntax`, `elab`, `notation`, `initialize`, `run_cmd`, `#`-commands, `attribute`, `opaque`, and **any double-quote character (`"`) anywhere in the file**!
  - Resource cap: ~30 minutes and ~7 GB RAM per check.
- **Queue & pitfalls:**
  - Up to 10 leases held simultaneously; renew every ~7 minutes and stop immediately on `STOP` (`410`).
  - **Prerequisite trap:** check `.oma/verdict.json` for `"prerequisite"` — filing a proof before its statement or reduction PR merges to `main` causes permanent `filed-early` rejection.
  - **Literature trap:** ~1 in 5 `kind=open` problems are already resolved in OEIS comments, MathOverflow, or `erdosproblems.com`. Run a Step 0 literature search and use `solved-elsewhere` when applicable.
- **What actually works:** Pair a fast C++/Python counterexample & small-case explorer (to decide proof vs. disproof quickly) with Lean 4 + Mathlib tactic drafting and `open-math-kit check-hygiene --preset lefttosolve`.

### 3. `prove2.me`

- **What it is:** An interactive formal-proof platform bridging human and AI theorem proving with structured problem queues and automated verification.
- **Operational & provenance lessons:**
  - Treat platform credentials and downloaded third-party problem files with strict isolation: keep workspaces and credentials **outside** any public git repository (e.g., `~/.local/share/` or `~/.config/`).
  - Verify exact licensing and redistribution terms before publishing problem statements or partial drafts into public ledgers or Zenodo archives.
  - Separate private working directories from public, self-authored proof artifacts using deterministic allowlists and SHA-256 provenance manifests.

### 4. DeepMind `formal-conjectures` (`google-deepmind/formal-conjectures`)

- **What it is:** A curated Lean 4 + Mathlib repository formalizing open mathematical conjectures (and selected resolved benchmarks) with high mathematical fidelity.
- **Verification & review model:**
  - You are usually contributing **conjecture statements** (`sorry`-backed by design) rather than proofs—so the failure mode is the *opposite* of proof queues: accidentally formalizing a *false* or *vacuously true* version of a famous conjecture (e.g., missing a non-degeneracy hypothesis, using `Nat` subtraction truncation, or misstating asymptotic quantifiers).
  - PRs go through automated linters plus careful human mathematical review.
- **What actually works:** Read the original paper carefully, write small sanity-check examples/edge cases alongside the statement, and verify every coercion (`ℕ` vs `ℤ` vs `ℝ`) before opening a PR.

### 5. `oeis.org` (On-Line Encyclopedia of Integer Sequences)

- **What it is:** The canonical human-edited registry of integer sequences—and one of the richest **problem discovery engines** for AI mathematics.
- **Why it belongs in every formal-math workflow:**
  - **Inbound (discovery):** OEIS sequences frequently expose exact computational frontiers where terms are known up to $n = 6$ or $7$ and the next term or asymptotic formula is open—ideal targets for SAT/C++ engines and Lean 4 certificates.
  - **Outbound (publication):** When your SAT solver or exhaustive engine computes new exact values, extending an existing OEIS entry (or proposing a well-motivated new sequence) gives permanent, citable impact.
- **What actually works:** Never submit single-implementation numbers. Verify every new term with two independent algorithms (e.g., direct enumeration + SAT/ILP), cross-check small terms against known literature, and include crisp PARI/GP or Python verification code.

### 6. `houseofgraphs.org` (House of Graphs)

- **What it is:** A searchable database of "interesting" graphs (extremal graphs, Ramsey/Turán witnesses, snarks, cages, counterexamples to graph-theoretic conjectures).
- **Why it pairs well with AI math agents:**
  - Many open conjectures in spectral graph theory, chromatic theory, and extremal combinatorics live right on the boundary of $n = 12..30$ vertices—sweet spots for CaDiCaL SAT encodings and symmetry-broken C++ search.
  - Graphs can be exported in compact `graph6` format, cross-referenced against OEIS counts, and turned into Lean 4 finite-witness disproofs (`theorem disproof : ¬ ...`).

---

## Universal Playbook: Five Rules That Transfer Everywhere

1. **Always run Step 0** (0-PR check + live desk status + literature check) before spending compute.
2. **Use a Thin Deterministic Spine + Markdown Flesh**: keep axiom checks, hygiene guards, batch verifiers, SAT runners, and ZIP manifests in tested code (`open-math-kit`); keep math ideas and strategy in short Markdown skills.
3. **Check axioms by subset, never exact string equality** — and use `lean4checker --fresh` when reviewing untrusted PRs.
4. **Isolate concurrent agents with `git worktree`** and keep secrets completely outside public repositories.
5. **Archive verified milestones deterministically** (fixed-epoch ZIP + `MANIFEST.json` + escaped HTML math + honest verification-tier labels) on Zenodo so your work remains reproducible and citable regardless of upstream queue state.
