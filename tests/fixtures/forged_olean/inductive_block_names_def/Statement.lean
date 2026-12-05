def collatzStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1
def NeverReachesOne (n : Nat) : Prop := ∀ k, Nat.repeat collatzStep k n ≠ 1
theorem collatz : ∀ n, 0 < n → ¬ NeverReachesOne n := sorry
