mutual
inductive Even' : Nat → Prop
  | zero : Even' 0
  | succ : Odd' n → Even' (n+1)
inductive Odd' : Nat → Prop
  | succ : Even' n → Odd' (n+1)
end
theorem thm : Even' 2 := .succ (.succ .zero)
