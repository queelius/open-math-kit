# Certificate Engines

High-speed C++20 proof-certificate generators designed to emit compact, machine-checkable witnesses for Lean 4 kernel verifiers.

The core philosophy is **untrusted search in C++20, trusted verification in Lean 4**: an optimized native engine finds a minimal proof DAG or refutation witness in milliseconds, and a small, zero-`sorry` Lean 4 kernel checker replays it using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. `exact_dag.cpp` — Bottom-Up Subcube `LowerBin` DAG Engine

`exact_dag.cpp` computes exact binary-gate circuit lower bounds and JSON DAG certificates for Boolean functions on $n \le 7$ inputs (truth tables up to 128 bits, represented in native `unsigned __int128`).

### How `LowerBin` Subcube-DAG Verification Works

Proving that a Boolean function $f : \{0,1\}^n \to \{0,1\}$ has no fan-in-2 AND/OR/NOT circuit of fewer than $k$ binary gates via naive brute-force search blows up exponentially for $n \ge 5$. The `LowerBin` subcube-DAG architecture breaks this barrier with three ingredients:

1. **Polarity-canonical wire normalization (`canon`)**: every wire on a subcube mask $M$ is canonicalized to $\min(w \cap M, M \setminus w)$, collapsing input/gate inversions and eliminating NOT gates from the binary-gate search space.
2. **Bottom-up subcube dynamic programming**: all $3^n$ subcubes of $\{0,1\}^n$ are processed in increasing dimension $d = 1, \dots, n$. Each proved subcube lower bound $L(S)$ becomes a reusable pruning lemma (`boundCloses`) for higher-dimensional faces containing $S$.
3. **Memoized DAG forest emission**: reachable search states `(remaining_fuel, sorted_wire_set)` are deduplicated into a compact DAG (`forest` + `links`) plus only the subset of subcube bounds (`used_bound_indices`) that actually fired during pruning. When the lower bound is tight, the engine also extracts the witness circuit history (`circuit_hist`).

### Empirical Performance

- **100% hit rate on `n = 7` exact circuit-size targets** in the `pequalnp.com` `V_meta` family, with typical solve times around **~0.13 seconds** per function on a single CPU core.
- Certificates remain compact enough to compile cleanly inside Lean 4 without `native_decide` or excessive kernel heartbeats.

### Build & Run

```bash
g++ -O3 -std=c++20 -Wall -Wextra -o exact_dag engines/exact_dag.cpp

# Example: 3-input parity (truth table 0x96 = 0b10010110)
./exact_dag 3 0x96

# Emit a JSON DAG certificate for a target lower bound:
./exact_dag 6 0xfeff800000000000 --target-lb 8 --json-out cert.json
```

CLI options:

| Flag | Description | Default |
|---|---|---|
| `<n>` | Number of Boolean inputs (`1..7`) | required |
| `<T_dec_or_0xHex>` | Truth table in decimal or `0x...` hex | required |
| `--target-lb M` | Directly prove `LowerBin >= M` (refuting `fuel = M - 1`) | auto-increment |
| `--node-limit N` | Root DAG node budget | `8000` |
| `--sub-limit S` | Subcube DAG node budget | `1500` |
| `--json-out FILE` | Write reachable subcube DAG + witness JSON certificate | none |

Exit codes:
- `0` — lower bound proved (`RESULT PROVED ...`)
- `10` — smaller circuit found (`RESULT FOUND_CIRCUIT ...`)
- `20` — node limit reached before closing the bound (`RESULT LIMIT ...`)

---

## 2. The `FreeAIG` Method (Compact Monotone Circuit Lower Bounds)

For monotone Boolean functions where the goal is proving that **NOT gates save nothing** (every fan-in-2 AND/OR/NOT circuit of size $s$ has an equivalent monotone circuit of size $\le s$), a two-tier strategy works exceptionally well:

- **Tier 1 (`FreeAIG` / `ofSearchReject`)**: represents candidate fan-in-2 AIGs (And-Inverter Graphs) modulo input/wire symmetry and prunes infeasible branches by checking minterm/maxterm separation on witness pairs. When the function has high monotone structure, the resulting Lean 4 certificate is remarkably compact — typically **~50 KB** of self-contained Lean source that compiles in seconds.
- **Tier 2 (`LowerBin` Subcube-DAG fallback)**: when a monotone function has a deeper search tree where flat `FreeAIG` pruning exceeds size or heartbeat budgets, falling back to `exact_dag.cpp` (`LowerBin` subcube-DAG) closes the lower bound by factoring the proof across subcubes.

Together, Tier 1 (`FreeAIG`) + Tier 2 (`LowerBin`) cover both shallow-certificate speed (~50 KB proofs) and deep-search completeness (100% hit rate on $n=7$ exact targets).

---

## Attribution & License

Licensed under **Apache-2.0** (see root `LICENSE` and `NOTICE`).

- The `LowerBin` / `lowerDagF` subcube-DAG verification scheme mirrored by `exact_dag.cpp` is inspired by and adapted to match the merged Lean 4 proof `V_meta_94657__k11.lean` by **Seonglae Cho** (`seonglae`, `open-goat/pequalnp-proofs` PR #92490, Apache-2.0).
- The `FreeAIG` / `ofSearchReject` monotone lower-bound pattern traces to merged proofs in `open-goat/pequalnp-proofs` by **`xyzzyy`** (PR #88922) and **`therealjaredcodling`** (PR #48758), both Apache-2.0.
