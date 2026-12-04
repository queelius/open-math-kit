def log2' (n : Nat) : Nat := if h : n < 2 then 0 else 1 + log2' (n / 2)
termination_by n
decreasing_by omega
theorem thm : log2' 8 = 3 := by
  rw [log2']; simp; rw [log2']; simp; rw [log2']; simp; rw [log2']; simp
