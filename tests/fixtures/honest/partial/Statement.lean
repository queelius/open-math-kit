partial def loop (n : Nat) : Nat := if n > 100 then n else loop (n + 1)
def Target : Prop := 2 + 2 = 4
theorem thm : Target := sorry
