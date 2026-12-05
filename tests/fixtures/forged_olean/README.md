# Forged `.olean` regression cases

Each `Proof.lean` writes its own `.olean` while it compiles (`mkModuleData`,
edited constant tables, `saveModuleData` on the `-o` path, then exit 0). This is
what an untrusted candidate can always do. Against the matching `Statement.lean`,
`check_proof_against_statement` must reject every case.

- `inductive_ghost_entry`: `Aux1993.all` names a table entry stored under the key
  `Ghost` whose constant is an inductive named `Target`. Kernel replay builds that
  inductive and skips the statement's `def Target := 2 + 2 = 5`, while the `.olean`
  still reports the honest definition.
- `inductive_block_names_def`: an inductive's `all` list names the statement's
  definition `NeverReachesOne`, so replay treats a Collatz-style predicate as an
  empty inductive family and the "proof" goes through.
- `redeclares_trusted`: the `.olean` adds a copy of the toolchain theorem
  `Nat.add_comm` whose proof is `sorry`.
- `cached_data_hides_fvar`: the "proof" applies `fun h : False => h.elim` to the
  free variable `_kernel_fresh.0`, which is the name the kernel itself gives `h`
  while checking the function, and clears the cached "has free variables" bit of
  the nodes that contain it. The kernel skips its free-variable check, resolves
  the variable to `h : False`, and accepts `2 + 2 = 5`.
- `name_hash_forged`, `level_data_forged`, `expr_hash_forged`: an otherwise
  honest `.olean` with one cached word changed (a name's hash, a universe level's
  data, or the hash bits of the expression `True`). These are rejected by the
  cached-data check before anything uses them.

Found by independent (AI) review of open-math-kit 0.2.0 before release.
