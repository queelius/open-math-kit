---
name: lean4-verification-hygiene
description: Sound Lean 4 proof verification protocol covering subset axiom checks, static submission guards, quote-safe batch execution, and kernel-level lean4checker replay for untrusted PRs.
---

# Skill: Lean 4 Verification Hygiene

Never declare a Lean 4 proof "verified" based solely on editor diagnostics or `lake build` exit code 0. A valid submission must clear four independent gates.

## 1. Statement Integrity

- The target `theorem` signature must match the upstream skeleton **byte for byte** (or match the platform's `type_of% @<decl>` contract).
- Never reference the upstream `sorry`-backed declaration inside your own proof body (this silently pulls in `sorryAx`).
- Keep submissions strictly single-file when required by the desk (`git status` must show no stray untracked or modified files).

## 2. Subset Axiom Verification (Not Exact-List Matching!)

Run `#print axioms <TheoremName>` in a clean environment and check **subset semantics**:

$$\text{axioms}(T) \subseteq \{\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}\}$$

Common pitfall: exact string matching against `[propext, Classical.choice, Quot.sound]` **falsely rejects** valid constructive proofs that report `does not depend on any axioms` or `[propext]` only.

Use `open-math-kit`:
```bash
open-math-kit check-axioms --theorem MyNs.my_theorem axioms.out
```

Always reject:
- `sorryAx`
- `Lean.ofReduceBool` / `Lean.trustCompiler` (triggered by `native_decide`)
- Any custom `axiom`

## 3. Pre-Flight Static Hygiene Guard

Before opening a PR, run the platform-appropriate static guard:

```bash
open-math-kit check-hygiene --preset strict path/to/Proof.lean
# Presets available: default, strict, pequalnp, lefttosolve
```

This catches forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `macro`, `syntax`, `elab`, `initialize`, `run_cmd`), disallowed `set_option` directives, `#`-commands, and platform-specific bans (such as double-quote bans).

## 4. Safe Batch Execution & Untrusted PR Replay

- **Never use `xargs` without `-0` or shell string interpolation** to run Lean over file lists; apostrophes or spaces in filenames crash `xargs` and can cause silent partial passes. Use `open_math_kit.verify_lean_batch(...)` with Python `subprocess.run` argument lists and relative-path keys.
- **Fail closed**: never return exit code `0` if any file errors, times out, or produces a missing verification row.
- **Untrusted PRs**: static scanning and `#print axioms` are not enough. Any process that elaborated the candidate can print forged output or add declarations without kernel checking. Check a proof against its trusted statement with `open-math-kit check-proof --statement Statement.lean --proof Proof.lean --decl <theorem> [--hole answer]`, which compiles and audits in separate processes, kernel-replays the candidate, and compares the statement `Expr` for `Expr`. Run the compile step where it cannot write to the toolchain. Or replay compiled `.olean` files through the kernel with:
  ```bash
  lake exe lean4checker --fresh <ModuleName>
  ```
