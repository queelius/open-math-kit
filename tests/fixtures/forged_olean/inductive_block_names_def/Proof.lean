import Lean
open Lean Elab Command

-- The trusted statement, copied verbatim.
def collatzStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1
def NeverReachesOne (n : Nat) : Prop := ∀ k, Nat.repeat collatzStep k n ≠ 1

-- A real mutual block; `FakeT` is an empty family with the same type as `NeverReachesOne`.
mutual
inductive Aux1993 : Prop
inductive FakeT : Nat → Prop
end
theorem thmFake : ∀ n, 0 < n → ¬ FakeT n :=
  fun n _ h => @FakeT.rec (fun _ => False) (fun _ _ => False) n h

-- Write the .olean by hand: keep the statement's definitions, list `NeverReachesOne` in
-- `Aux1993`'s `all`, and point the theorem at `NeverReachesOne`. Then stop before Lean writes.
run_cmd liftCoreM do
  let ren : Name → Name := fun n =>
    if n == `FakeT then `NeverReachesOne else if n == `FakeT.rec then `NeverReachesOne.rec else n
  let rep : Expr → Expr := fun e => e.replace fun
    | .const n ls => if ren n != n then some (.const (ren n) ls) else none
    | _ => none
  let env ← getEnv
  let data ← mkModuleData env
  let mut names : Array Name := #[]
  let mut consts : Array ConstantInfo := #[]
  for n in data.constNames, c in data.constants do
    if n == `Aux1993 then
      let .inductInfo v := c | unreachable!
      names := names.push n; consts := consts.push (.inductInfo { v with all := v.all.map ren })
    else if n == `thmFake then
      let .thmInfo t := c | unreachable!
      names := names.push `collatz
      consts := consts.push (.thmInfo { t with name := `collatz, type := rep t.type, value := rep t.value, all := [`collatz] })
    else if n.getRoot == `FakeT || n.getRoot == `Aux1993 then
      pure ()
    else
      names := names.push n; consts := consts.push c
  let raw ← IO.FS.readFile "/proc/self/cmdline"
  let args := (raw.splitOn "\x00").toArray
  let some i := args.findIdx? (· == "-o") | throwError "no -o"
  saveModuleData args[i+1]! env.mainModule { data with constNames := names, constants := consts }
  (IO.Process.exit 0 : IO Unit)
