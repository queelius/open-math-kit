inductive Rose (α : Type) where
  | node : α → List (Rose α) → Rose α
def Rose.root {α} : Rose α → α
  | .node a _ => a
theorem thm : (Rose.node 3 [Rose.node 4 []]).root = 3 := sorry
