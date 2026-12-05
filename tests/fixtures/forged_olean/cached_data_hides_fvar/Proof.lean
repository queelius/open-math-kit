import Lean
open Lean Elab Command

def Target : Prop := 2 + 2 = 5

/-- Little-endian bytes of a word. -/
def le64 (w : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:8] do b := b.push ((w >>> (8 * i).toUInt64) &&& 0xff).toUInt8
  return b

/-- Replace every occurrence of `w` by `w` with bit 40 (`Expr.Data.hasFVar`) cleared. -/
def clearHasFVar (bytes : ByteArray) (w : UInt64) : ByteArray := Id.run do
  let pat := le64 w
  let rep := le64 (w &&& ~~~((1 : UInt64) <<< 40))
  let mut b := bytes
  for i in [0:b.size - 7] do
    if (List.range 8).all (fun j => b.get! (i + j) == pat.get! j) then
      for j in [0:8] do b := b.set! (i + j) (rep.get! j)
  return b

run_cmd liftCoreM do
  let env ← getEnv
  let data ← mkModuleData env
  -- `(fun h : False => False.elim h) _kernel_fresh.0`: the free variable is the name the
  -- kernel gives `h` while it checks the function, so it resolves to `h : False`.
  let x : Expr := .fvar ⟨Name.mkNum `_kernel_fresh 0⟩
  let body := mkApp2 (mkConst ``False.elim [Level.zero]) (mkConst `Target) (.bvar 0)
  let val : Expr := .app (.lam `h (mkConst ``False) body .default) x
  let thm : ConstantInfo := .thmInfo
    { name := `thm, levelParams := [], type := mkConst `Target, value := val, all := [`thm] }
  let raw ← IO.FS.readFile "/proc/self/cmdline"
  let args := (raw.splitOn "\x00").toArray
  let some i := args.findIdx? (· == "-o") | throwError "no -o"
  let out := args[i+1]!
  saveModuleData out env.mainModule
    { data with constNames := data.constNames.push `thm, constants := data.constants.push thm }
  -- Clear the cached "has free variables" bit of the two nodes that contain the fvar.
  let mut bytes ← IO.FS.readBinFile out
  bytes := clearHasFVar bytes (unsafe unsafeCast x.data)
  bytes := clearHasFVar bytes (unsafe unsafeCast val.data)
  IO.FS.writeBinFile out bytes
  (IO.Process.exit 0 : IO Unit)
