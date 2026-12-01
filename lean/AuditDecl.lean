/-
AuditDecl.lean — Standalone Lean 4 Environment/AST declaration auditor.

Compatible with Lean 4.16 through 4.36 (uses only core `Lean` APIs, no Mathlib
dependency). Inspects the elaborated `Lean.Environment` directly via
`Lean.collectAxioms` and emits structured JSON for a target declaration:

  {"name": "...", "kind": "...", "type": "...", "axioms": [...],
   "direct_deps": [...], "contains_sorry": false}

Because axioms, type, and direct dependencies are read directly from the kernel
`Environment` rather than scraping `#print axioms` text logs, this auditor is
immune to `run_cmd logInfo` spoofing. Passing an optional `<nonce>` prefixes
the single authoritative JSON line with `OPEN_MATH_KIT_AUDIT <nonce> ` so
callers can also reject forged stdout lines.

Usage (positional arguments avoid Lean CLI flag interception on Lean 4.16+):
  lake env lean --run lean/AuditDecl.lean file <Path.lean> <DeclName> [nonce]
  lake env lean --run lean/AuditDecl.lean module <ModuleName> <DeclName> [nonce]

Exit codes:
  0  Target declaration found and audited (JSON emitted to stdout).
  1  Usage error, elaboration/import error, or declaration not found.
-/
import Lean

open Lean

private def constKindStr : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

/-- Return used constants from a declaration's value.
Matches `ConstantInfo` directly because on Lean >= 4.30 `ci.value?` returns
`none` for theorems. -/
private def valueUsedConstants : ConstantInfo → Array Name
  | .thmInfo t => t.value.getUsedConstants
  | .defnInfo d => d.value.getUsedConstants
  | .opaqueInfo o => o.value.getUsedConstants
  | _ => #[]

/-- Deduplicate and lexicographically sort an array of `Name` strings. -/
private def sortedUniqueNames (names : Array Name) (exclude? : Option Name := none) : Array String :=
  let strs := names.foldl (init := (#[] : Array String)) fun acc n =>
    match exclude? with
    | some ex => if n == ex then acc else acc.push n.toString
    | none => acc.push n.toString
  let sorted := strs.qsort (· < ·)
  sorted.foldl (init := (#[] : Array String)) fun acc s =>
    if acc.back? == some s then acc else acc.push s

/-- Collect axioms and pretty-print a declaration's type in the given `Environment`.
Uses the public `Lean.collectAxioms` API (stable across Lean 4.16–4.36). -/
private def inspectDecl (env : Environment) (declName : Name) (ci : ConstantInfo) :
    IO (Array Name × String) := do
  let coreCtx : Core.Context := {
    fileName := "<audit>"
    fileMap := FileMap.ofString ""
  }
  let coreState : Core.State := { env := env }
  let metaAction : Meta.MetaM (Array Name × String) := do
    let axioms ← Lean.collectAxioms declName
    let fmt ← PrettyPrinter.ppExpr ci.type
    return (axioms, fmt.pretty)
  let (res, _) ← (metaAction.run' {}).toIO coreCtx coreState
  return res

/-- Load an `Environment` by importing a compiled `.olean` module. -/
private def loadModuleEnv (modName : Name) : IO Environment := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.importModules #[{ module := modName }] {}

/-- Elaborate a `.lean` source file and return its final `Environment`.
Elaboration messages (including `logInfo` from `run_cmd`) are captured in
`Command.State.messages` rather than printed to stdout. -/
private unsafe def loadFileEnv (filePath : String) : IO (Except String Environment) := do
  let input ← IO.FS.readFile (System.FilePath.mk filePath)
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let inputCtx := Parser.mkInputContext input filePath
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← Elab.processHeader header {} messages inputCtx
  let cmdState := Elab.Command.mkState env messages {}
  let s ← Elab.IO.processCommands inputCtx parserState cmdState
  if s.commandState.messages.hasErrors then
    let mut errLines : Array String := #[]
    for msg in s.commandState.messages.toList do
      if msg.severity == .error then
        errLines := errLines.push (← msg.toString)
    return .error (String.intercalate "\n" errLines.toList)
  return .ok s.commandState.env

private structure CliConfig where
  mode : String      -- "file" or "module"
  target : String    -- file path or module name
  declName : String
  nonce? : Option String := none

private def parseArgs : List String → Except String CliConfig
  | ["file", path, decl] =>
    .ok { mode := "file", target := path, declName := decl, nonce? := none }
  | ["file", path, decl, nonce] =>
    .ok { mode := "file", target := path, declName := decl, nonce? := some nonce }
  | ["module", mod, decl] =>
    .ok { mode := "module", target := mod, declName := decl, nonce? := none }
  | ["module", mod, decl, nonce] =>
    .ok { mode := "module", target := mod, declName := decl, nonce? := some nonce }
  | [path, decl] =>
    .ok { mode := "file", target := path, declName := decl, nonce? := none }
  | [path, decl, nonce] =>
    .ok { mode := "file", target := path, declName := decl, nonce? := some nonce }
  | _ =>
    .error "usage: lean --run AuditDecl.lean (file <File.lean> | module <Module>) <DeclName> [nonce]"

unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error err =>
      IO.eprintln err
      return (1 : UInt32)

  let env ← match cfg.mode with
    | "module" =>
      try
        loadModuleEnv cfg.target.toName
      catch e =>
        IO.eprintln s!"failed to import module '{cfg.target}': {e}"
        return (1 : UInt32)
    | _ =>
      match ← loadFileEnv cfg.target with
      | .ok e => pure e
      | .error err =>
        IO.eprintln s!"elaboration failed:\n{err}"
        return (1 : UInt32)

  let declName := cfg.declName.toName
  let some ci := env.find? declName
    | do
      IO.eprintln s!"declaration not found: {cfg.declName}"
      return (1 : UInt32)

  -- Collect transitive axioms and pretty-printed type straight from the kernel Environment.
  let (rawAxioms, typeStr) ← inspectDecl env declName ci
  let axioms := sortedUniqueNames rawAxioms

  -- Direct dependencies from both type and proof/value terms.
  let rawDeps := ci.type.getUsedConstants ++ valueUsedConstants ci
  let directDeps := sortedUniqueNames rawDeps (exclude? := some declName)

  let containsSorry :=
    rawAxioms.contains ``sorryAx ||
    rawDeps.contains ``sorryAx ||
    ci.type.hasSorry

  let obj := Json.mkObj [
    ("name", Json.str declName.toString),
    ("kind", Json.str (constKindStr ci)),
    ("type", Json.str typeStr),
    ("axioms", Json.arr (axioms.map Json.str)),
    ("direct_deps", Json.arr (directDeps.map Json.str)),
    ("contains_sorry", Json.bool containsSorry)
  ]

  match cfg.nonce? with
  | some tok => IO.println s!"OPEN_MATH_KIT_AUDIT {tok} {obj.compress}"
  | none => IO.println obj.compress
  return (0 : UInt32)
