inductive Tree where
  | node : List Tree → Tree
deriving Repr
def Tree.leaf : Tree := .node []
def Tree.isLeaf : Tree → Bool
  | .node [] => true
  | .node _ => false
theorem thm : Tree.leaf.isLeaf = true := sorry
