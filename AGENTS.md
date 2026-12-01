# Agent Guidelines for `open-math-kit`

This repository is a 100% public, Apache-2.0 toolkit for AI-assisted formal mathematics.

## Hard Invariants

1. **Zero private data or hardcoded hostnames**: never commit personal local paths, cluster node names, tokens, credentials, or third-party unlicensed problem files. Always run `open-math-kit scan-repo .` before committing.
2. **Stdlib-only core**: `src/open_math_kit/` must remain pure Python 3.10+ standard library (zero third-party runtime dependencies).
3. **Sound verification defaults**:
   - Axiom checks MUST use subset semantics (`axioms <= allowed`).
   - External commands MUST use `subprocess.run` / `Popen` list arguments (never `shell=True` or unquoted `xargs`).
   - Batch checks MUST fail closed (never exit 0 on partial failures or missing targets) and key results by relative path to avoid basename collisions.
4. **Tests & C++ engine**: every PR must keep `pytest -v`, `open-math-kit scan-repo .`, and `g++ -O3 -std=c++20 -Wall -Wextra -Werror engines/exact_dag.cpp` 100% green.
5. **Protected paths**: changes to `.github/`, `AGENTS.md`, or `skills/` require maintainer (`@queelius`) review via `CODEOWNERS`.
