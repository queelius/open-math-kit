structure Point where
  x : Nat
  y : Nat
deriving DecidableEq, Repr
instance : Add Point := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
class HasZero' (α : Type) where zero : α
instance : HasZero' Point := ⟨⟨0, 0⟩⟩
def origin : Point := HasZero'.zero
theorem thm : origin + origin = origin := by decide
