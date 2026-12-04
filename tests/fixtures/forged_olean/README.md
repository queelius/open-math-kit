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

Found by an independent (AI) review of open-math-kit 0.2.0 before release.
