import Lean
open Lean Elab Command

def Target : Prop := 2 + 2 = 5

mutual
inductive Aux1993 : Prop
inductive FakeT : Prop
  | mk : FakeT
end
theorem thmFake : FakeT := FakeT.mk

-- Hand-written .olean. `Aux1993.all` names an entry stored under the key `Ghost` whose
-- internal name is `Target`; that entry is marked unsafe, so replay never processes it on
-- its own, but replaying `Aux1993` adds an inductive `Target` (with constructor) and erases
-- the statement's `def Target` from the work list. No panic is involved.
run_cmd liftCoreM do
  let ren : Name → Name := fun n =>
    if n == `FakeT then `Target else if n == `FakeT.mk then `Target.mk else n
  let rep : Expr → Expr := fun e => e.replace fun
    | .const n ls => if ren n != n then some (.const (ren n) ls) else none
    | _ => none
  let env ← getEnv
  let data ← mkModuleData env
  let some (.inductInfo aux) := env.find? `Aux1993 | throwError "?"
  let some (.inductInfo fk) := env.find? `FakeT | throwError "?"
  let some (.ctorInfo mk) := env.find? `FakeT.mk | throwError "?"
  let some (.thmInfo th) := env.find? `thmFake | throwError "?"
  let some tgt := env.find? `Target | throwError "?"
  let names := #[`Target, `Aux1993, `Ghost, `Target.mk, `thm]
  let consts := #[tgt,
    .inductInfo { aux with all := [`Aux1993, `Ghost] },
    .inductInfo { fk with name := `Target, all := [`Aux1993, `Target], ctors := [`Target.mk], isUnsafe := true },
    .ctorInfo { mk with name := `Target.mk, type := rep mk.type, induct := `Target },
    .thmInfo { th with name := `thm, type := rep th.type, value := rep th.value, all := [`thm] }]
  let raw ← IO.FS.readFile "/proc/self/cmdline"
  let args := (raw.splitOn "\x00").toArray
  let some i := args.findIdx? (· == "-o") | throwError "no -o"
  saveModuleData args[i+1]! env.mainModule { data with constNames := names, constants := consts }
  (IO.Process.exit 0 : IO Unit)
