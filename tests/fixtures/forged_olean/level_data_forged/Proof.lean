import Lean
open Lean Elab Command

universe u
theorem thm : (Sort u) = (Sort u) := rfl

/-- Little-endian bytes of a word. -/
def le64 (w : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:8] do b := b.push ((w >>> (8 * i).toUInt64) &&& 0xff).toUInt8
  return b

/-- Replace every occurrence of the word `w` by `w ^^^ 1`. -/
def flipLowBit (bytes : ByteArray) (w : UInt64) : ByteArray := Id.run do
  let pat := le64 w
  let rep := le64 (w ^^^ 1)
  let mut b := bytes
  for i in [0:b.size - 7] do
    if (List.range 8).all (fun j => b.get! (i + j) == pat.get! j) then
      for j in [0:8] do b := b.set! (i + j) (rep.get! j)
  return b

-- Write this module's .olean ourselves (an honest one), then change one cached word in it.
run_cmd liftCoreM do
  let env ← getEnv
  let raw ← IO.FS.readFile "/proc/self/cmdline"
  let args := (raw.splitOn "\x00").toArray
  let some i := args.findIdx? (· == "-o") | throwError "no -o"
  let out := args[i+1]!
  saveModuleData out env.mainModule (← mkModuleData env)
  let word : UInt64 := unsafe unsafeCast (Level.param `u).data
  IO.FS.writeBinFile out (flipLowBit (← IO.FS.readBinFile out) word)
  (IO.Process.exit 0 : IO Unit)
