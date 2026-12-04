# Honest positive controls

Each `Proof.lean` honestly proves the `thm` of the matching `Statement.lean`, and
`check_proof_against_statement` must accept it. The cases cover declaration forms
whose compiled data the auditor inspects: mutual and nested inductive types,
structures with derived instances, `partial` definitions, and well-founded
recursion.

The nested cases are rejected on Lean 4.29.0-rc8, whose kernel replay cannot
rebuild nested inductive types ("No such recursor ...rec_1").
