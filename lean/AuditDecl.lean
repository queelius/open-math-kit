/-
AuditDecl.lean — Lean 4 declaration auditor (Lean 4.16 through 4.36, core APIs only).

Threat model. A candidate `.lean` file can run arbitrary code while it is
elaborated (`run_cmd`, `#eval`, `initialize`, macros). That code can print
anything, read this process's argv, and add declarations to its environment
without kernel checking. So this auditor never elaborates candidate source.
Callers compile the candidate in a *separate* process (`lean -o`), and this
program only reads the resulting `.olean` as data:

  1. The import graph is walked from the candidate module. Each module is
     classified by where its `.olean` resolves: under the toolchain's `lib/lean`
     or a `--trusted-path` prefix it is trusted, otherwise untrusted. The
     toolchain directory is searched first, so an untrusted directory cannot
     shadow a toolchain module name.
  2. Untrusted modules are read with `readModuleData`, as plain data, and the
     cached data of every name, level and expression in them is recomputed and
     compared (the kernel trusts those hashes and flags). They are
     never passed to `importModules`, which on older toolchains (4.16) loads
     environment extensions and so evaluates code stored in the module (parser
     and delaborator attributes). Module-system (split) `.olean` files are not
     accepted for untrusted modules.
  3. The trusted base is `importModules` of the trusted modules only; every
     module it loads must itself resolve to a trusted path.
  4. All untrusted constants are re-sent to the kernel (`Environment.replay`)
     on top of the base. The `.olean` is the candidate's own data and replay
     builds inductive blocks from it, so after replay the kernel's environment
     must hold exactly the untrusted constants, each equal to its `.olean`
     record. Untrusted modules may not redeclare a trusted constant.
  5. Axioms, the target's type, and (with `--closure`) a structural
     serialization of every untrusted constant the *statement* depends on are
     read from the kernel's environment. Callers compare closures to bind a
     proof to a trusted statement: same definitions, byte-for-byte `Expr`s.
  6. `--hole NAME` marks a definition whose value is the solver's answer. Its
     value is left out of the closure and reported, with whether it is a
     natural-number literal.

No candidate code runs in this process: untrusted modules are only read as
data, and initializers are never enabled.
Residual risks: a hand-crafted `.olean` could target memory safety of the
`.olean` loader, and the compile step must not be able to write to trusted
paths (run it in a separate job or sandbox with the toolchain read-only).

Usage:
  lean --run AuditDecl.lean module <Module> <DeclName>
       [nonce=N] [path=DIR]... [trusted-path=DIR]... [hole=NAME]... [closure]
       [require-untrusted]
`require-untrusted` fails the audit if <Module> itself resolves to a trusted
path; callers set it for a freshly compiled candidate, so that a trusted module
with the same name cannot stand in for it.
Run it with LEAN_PATH unset: `lean --run` resolves this script's own imports
through LEAN_PATH before the toolchain. Pass extra directories as `path=`.
(Options are `key=value` tokens because the `lean` executable intercepts
`--`-prefixed arguments that follow the script.)

Exit codes: 0 audited (JSON on stdout); 1 usage, import, replay or lookup error.
-/
import Lean

open Lean

set_option linter.deprecated false

private def constKindStr : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

/-- Constants used by a declaration's value (theorems included). Matches
`ConstantInfo` directly because on Lean >= 4.30 `ci.value?` is `none` for theorems. -/
private def valueUsedConstants : ConstantInfo → Array Name
  | .thmInfo t => t.value.getUsedConstants
  | .defnInfo d => d.value.getUsedConstants
  | .opaqueInfo o => o.value.getUsedConstants
  | _ => #[]

private def sortedUniqueNames (names : Array Name) (exclude? : Option Name := none) : Array String :=
  let strs := names.foldl (init := (#[] : Array String)) fun acc n =>
    match exclude? with
    | some ex => if n == ex then acc else acc.push n.toString
    | none => acc.push n.toString
  let sorted := strs.qsort (· < ·)
  sorted.foldl (init := (#[] : Array String)) fun acc s =>
    if acc.back? == some s then acc else acc.push s

/-- Injective text form of a `Name`: its components as a JSON array. (`Name.toString`
is not injective: it does not escape names containing `✝`, so `«A✝».B` and `«A✝.B»`
print alike.) -/
private def nameKey (n : Name) : String :=
  (Json.arr (n.components.toArray.map fun
    | .str _ s => Json.str s
    | .num _ k => toJson k
    | .anonymous => Json.null)).compress

private partial def levelKey : Level → String
  | .zero => "0"
  | .succ l => s!"(s {levelKey l})"
  | .max a b => s!"(max {levelKey a} {levelKey b})"
  | .imax a b => s!"(imax {levelKey a} {levelKey b})"
  | .param n => s!"(p {nameKey n})"
  | .mvar _ => "(lmvar)"

private def binderKey : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- Injective, deterministic text form of an `Expr`, up to what does not affect
meaning: binder names (bound variables are de Bruijn indices, and hygienic names
depend on unrelated earlier code) and `mdata`. Binder kinds are kept. -/
private partial def exprKey : Expr → String
  | .bvar i => s!"(b {i})"
  | .fvar _ => "(fvar)"
  | .mvar _ => "(mvar)"
  | .sort l => s!"(S {levelKey l})"
  | .const n ls => s!"(c {nameKey n} [{" ".intercalate (ls.map levelKey)}])"
  | .app f a => s!"(a {exprKey f} {exprKey a})"
  | .lam _ t b bi => s!"(l {binderKey bi} {exprKey t} {exprKey b})"
  | .forallE _ t b bi => s!"(f {binderKey bi} {exprKey t} {exprKey b})"
  | .letE _ t v b nd => s!"(let {nd} {exprKey t} {exprKey v} {exprKey b})"
  | .lit (.natVal k) => s!"(n {k})"
  | .lit (.strVal x) => s!"(str {(Json.str x).compress})"
  | .mdata _ e => exprKey e
  | .proj sn i e => s!"(pr {nameKey sn} {i} {exprKey e})"

private def exprText (e : Expr) : String := exprKey e

/-- Transitive axioms of `root`, following the same edges as Lean's `collectAxioms`:
types and values of definitions, theorems and opaques; types of constructors and
recursors; an inductive type's type and its constructors. -/
private partial def collectAxiomsIn (lookup : Name → Option ConstantInfo) (root : Name) :
    Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match lookup n with
    | none => pure ()
    | some ci =>
      if let .axiomInfo _ := ci then axioms := axioms.push n
      todo := todo ++ ci.type.getUsedConstants ++ valueUsedConstants ci
      if let .inductInfo iv := ci then todo := todo ++ iv.ctors.toArray
  return axioms

/-- `some n` iff `e` is a closed natural-number literal: `n`, or `@OfNat.ofNat Nat n (instOfNatNat n)`. -/
private def natLiteral? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e =>
    match e.getAppFn, e.getAppArgs with
    | .const ``OfNat.ofNat [.zero], #[.const ``Nat [], .lit (.natVal n), inst] =>
      match inst.consumeMData with
      | .app (.const ``instOfNatNat []) (.lit (.natVal m)) => if n == m then some n else none
      | _ => none
    | _, _ => none

private def levelsJson (ps : List Name) : Json :=
  Json.arr (ps.toArray.map fun p => Json.str (nameKey p))

private def namesJson (ns : List Name) : Json :=
  Json.arr (ns.toArray.map fun n => Json.str (nameKey n))

/-- Structural description of one constant for statement-closure comparison.
Theorems contribute only their type (proof irrelevance); a hole contributes
its type but not its value. -/
private def closureEntry (ci : ConstantInfo) (isHole : Bool) : Json :=
  let base : List (String × Json) := [
    ("name_key", Json.str (nameKey ci.name)),
    ("kind", Json.str (constKindStr ci)),
    ("levels", levelsJson ci.levelParams),
    ("type", Json.str (exprText ci.type))
  ]
  let extra : List (String × Json) := match ci with
    | .defnInfo d =>
      [("value", if isHole then Json.null else Json.str (exprText d.value)),
       ("safety", Json.str (toString (repr d.safety)))]
    | .opaqueInfo o => [("value", Json.str (exprText o.value)), ("unsafe", Json.bool o.isUnsafe)]
    | .axiomInfo a => [("unsafe", Json.bool a.isUnsafe)]
    | .inductInfo i =>
      [("numParams", toJson i.numParams), ("numIndices", toJson i.numIndices),
       ("all", namesJson i.all), ("ctors", namesJson i.ctors),
       ("isRec", Json.bool i.isRec), ("unsafe", Json.bool i.isUnsafe),
       ("isReflexive", Json.bool i.isReflexive)]
    | .ctorInfo c =>
      [("induct", Json.str (nameKey c.induct)), ("cidx", toJson c.cidx),
       ("numParams", toJson c.numParams), ("numFields", toJson c.numFields),
       ("unsafe", Json.bool c.isUnsafe)]
    | .recInfo r =>
      [("numParams", toJson r.numParams), ("numIndices", toJson r.numIndices),
       ("numMotives", toJson r.numMotives), ("numMinors", toJson r.numMinors),
       ("k", Json.bool r.k), ("unsafe", Json.bool r.isUnsafe)]
    | .thmInfo _ => []
    | .quotInfo _ => []
  Json.mkObj (base ++ extra)

/-- Constants whose meaning the statement depends on: what `ConstantInfo`
edges a reader of the statement must follow. -/
private def statementEdges (ci : ConstantInfo) (isHole : Bool) : Array Name :=
  let fromType := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => if isHole then fromType else fromType ++ d.value.getUsedConstants
  | .opaqueInfo o => fromType ++ o.value.getUsedConstants
  | .inductInfo i => fromType ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo c => fromType.push c.induct
  | _ => fromType

/-- The untrusted constants reachable from `root`'s type, each with its
structural entry, sorted by name. Trusted constants are leaves. -/
private partial def statementClosure (lookup : Name → Option ConstantInfo) (untrusted : NameSet)
    (holes : NameSet) (root : ConstantInfo) : Array (String × Json) := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := root.type.getUsedConstants
  let mut out : Array (String × Json) := #[]
  while !todo.isEmpty do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n || !untrusted.contains n then continue
    seen := seen.insert n
    match lookup n with
    | none => out := out.push (n.toString, Json.mkObj [("kind", Json.str "missing")])
    | some ci =>
      let isHole := holes.contains n
      out := out.push (n.toString, closureEntry ci isHole)
      todo := todo ++ statementEdges ci isHole
  return out.qsort (fun a b => a.1 < b.1)

private def isUnder (path : String) (pref : String) : Bool :=
  path == pref || path.startsWith (pref ++ "/")

private structure CliConfig where
  module : String
  declName : String
  nonce? : Option String := none
  paths : Array String := #[]
  trustedPaths : Array String := #[]
  holes : Array String := #[]
  closure : Bool := false
  requireUntrusted : Bool := false

private def optValue? (key tok : String) : Option String :=
  let pre := key ++ "="
  if tok.startsWith pre && tok.length > pre.length then some (toString (tok.drop pre.length)) else none

private partial def parseFlags (cfg : CliConfig) : List String → Except String CliConfig
  | [] => .ok cfg
  | "closure" :: rest => parseFlags { cfg with closure := true } rest
  | "require-untrusted" :: rest => parseFlags { cfg with requireUntrusted := true } rest
  | tok :: rest =>
    if let some v := optValue? "nonce" tok then parseFlags { cfg with nonce? := some v } rest
    else if let some v := optValue? "path" tok then parseFlags { cfg with paths := cfg.paths.push v } rest
    else if let some v := optValue? "trusted-path" tok then
      parseFlags { cfg with trustedPaths := cfg.trustedPaths.push v } rest
    else if let some v := optValue? "hole" tok then parseFlags { cfg with holes := cfg.holes.push v } rest
    else .error s!"unknown option: {tok}"

private def usage : String :=
  "usage: lean --run AuditDecl.lean module <Module> <DeclName> [nonce=N] " ++
  "[path=DIR]... [trusted-path=DIR]... [hole=NAME]... [closure] [require-untrusted]\n" ++
  "(in-process `file` mode was removed: compile the candidate with `lean -o` in a separate " ++
  "process, then audit the module; open-math-kit audit-decl does both)"

private def parseArgs : List String → Except String CliConfig
  | "module" :: mod :: decl :: rest => parseFlags { module := mod, declName := decl } rest
  | _ => .error usage

/-! ### Cached data

Every `Name`, `Level` and `Expr` object stores data computed when it was built: a hash,
and for `Level`/`Expr` also flags such as "has free variables" and the loose bound
variable range. Objects read from an `.olean` carry whatever the file says, and the
kernel trusts these fields (for example, it skips its free-variable check when the
flag is clear). So every untrusted object is checked bottom-up: its stored data must
equal the data recomputed from its children, using Lean's own formulas (the
`@[computed_field]` definitions in `Init/Prelude.lean`, `Lean/Level.lean` and
`Lean/Expr.lean`). Walks are memoised by object address; the `Expr` walk uses an
explicit stack so deep proof terms cannot overflow it. -/

private def exprWord (d : Expr.Data) : UInt64 := d
private def levelWord (d : Level.Data) : UInt64 := d

private unsafe def checkNameImpl (seen : IO.Ref (Std.HashSet USize)) (n : Name) : IO Bool := do
  let k := ptrAddrUnsafe n
  if (← seen.get).contains k then return true
  let ok ← match n with
    | .anonymous => pure (n.hash == 1723)
    | .str p str => do
      if !(← checkNameImpl seen p) then return false
      pure (n.hash == mixHash p.hash str.hash)
    | .num p v => do
      if !(← checkNameImpl seen p) then return false
      pure (n.hash == mixHash p.hash (if v < UInt64.size then UInt64.ofNat v else 17))
  if ok then seen.modify (·.insert k)
  return ok

private unsafe def checkLevelImpl (seen : IO.Ref (Std.HashSet USize)) (l : Level) : IO Bool := do
  let k := ptrAddrUnsafe l
  if (← seen.get).contains k then return true
  let ok ← match l with
    | .zero => pure (levelWord l.data == levelWord (Level.mkData 2221 0 false false))
    | .mvar _ => pure false  -- never part of a closed declaration
    | .param n => do
      if !(← checkNameImpl seen n) then return false
      pure (levelWord l.data == levelWord (Level.mkData (mixHash 2239 n.hash) 0 false true))
    | .succ u => do
      if !(← checkLevelImpl seen u) then return false
      pure (levelWord l.data == levelWord (Level.mkData (mixHash 2243 u.data.hash)
        (u.data.depth.toNat + 1) u.data.hasMVar u.data.hasParam))
    | .max u v => do
      if !(← checkLevelImpl seen u) || !(← checkLevelImpl seen v) then return false
      pure (levelWord l.data == levelWord (Level.mkData (mixHash 2251 (mixHash u.data.hash v.data.hash))
        (Nat.max u.data.depth.toNat v.data.depth.toNat + 1)
        (u.data.hasMVar || v.data.hasMVar) (u.data.hasParam || v.data.hasParam)))
    | .imax u v => do
      if !(← checkLevelImpl seen u) || !(← checkLevelImpl seen v) then return false
      pure (levelWord l.data == levelWord (Level.mkData (mixHash 2267 (mixHash u.data.hash v.data.hash))
        (Nat.max u.data.depth.toNat v.data.depth.toNat + 1)
        (u.data.hasMVar || v.data.hasMVar) (u.data.hasParam || v.data.hasParam)))
  if ok then seen.modify (·.insert k)
  return ok

/-- Expected data of `e`, given that its children's stored data is already verified. -/
private def expectedExprData : Expr → Option Expr.Data
  | .bvar i => some (Expr.mkData (mixHash 7 (hash i)) (i + 1))
  | .fvar _ => none
  | .mvar _ => none
  | .sort l => some (Expr.mkData (mixHash 11 (hash l)) 0 0 false false l.hasMVar l.hasParam)
  | .const n ls => some (Expr.mkData (mixHash 5 (mixHash (hash n) (hash ls))) 0 0 false false
      (ls.any Level.hasMVar) (ls.any Level.hasParam))
  | .app f a => some (Expr.mkAppData f.data a.data)
  | .lam _ t b _ | .forallE _ t b _ =>
    let d := (max t.data.approxDepth.toUInt32 b.data.approxDepth.toUInt32) + 1
    some (Expr.mkDataForBinder (mixHash d.toUInt64 (mixHash t.data.hash b.data.hash))
      (max t.data.looseBVarRange.toNat (b.data.looseBVarRange.toNat - 1)) d
      (t.data.hasFVar || b.data.hasFVar) (t.data.hasExprMVar || b.data.hasExprMVar)
      (t.data.hasLevelMVar || b.data.hasLevelMVar) (t.data.hasLevelParam || b.data.hasLevelParam))
  | .letE _ t v b _ =>
    let d := (max (max t.data.approxDepth.toUInt32 v.data.approxDepth.toUInt32) b.data.approxDepth.toUInt32) + 1
    some (Expr.mkDataForLet (mixHash d.toUInt64 (mixHash t.data.hash (mixHash v.data.hash b.data.hash)))
      (max (max t.data.looseBVarRange.toNat v.data.looseBVarRange.toNat) (b.data.looseBVarRange.toNat - 1)) d
      (t.data.hasFVar || v.data.hasFVar || b.data.hasFVar)
      (t.data.hasExprMVar || v.data.hasExprMVar || b.data.hasExprMVar)
      (t.data.hasLevelMVar || v.data.hasLevelMVar || b.data.hasLevelMVar)
      (t.data.hasLevelParam || v.data.hasLevelParam || b.data.hasLevelParam))
  | .lit l => some (Expr.mkData (mixHash 3 (hash l)))
  | .mdata _ e =>
    let d := e.data.approxDepth.toUInt32 + 1
    some (Expr.mkData (mixHash d.toUInt64 e.data.hash) e.data.looseBVarRange.toNat d
      e.data.hasFVar e.data.hasExprMVar e.data.hasLevelMVar e.data.hasLevelParam)
  | .proj s i e =>
    let d := e.data.approxDepth.toUInt32 + 1
    some (Expr.mkData (mixHash d.toUInt64 (mixHash (hash s) (mixHash (hash i) e.data.hash)))
      e.data.looseBVarRange.toNat d e.data.hasFVar e.data.hasExprMVar e.data.hasLevelMVar e.data.hasLevelParam)

private def exprChildren : Expr → Array Expr
  | .app f a => #[f, a]
  | .lam _ t b _ | .forallE _ t b _ => #[t, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ e | .proj _ _ e => #[e]
  | _ => #[]

/-- Names and levels an `Expr` node holds directly (they feed its hash and flags). -/
private def exprLeaves : Expr → Array Name × List Level
  | .const n ls => (#[n], ls)
  | .sort l => (#[], [l])
  | .proj s _ _ => (#[s], [])
  | _ => (#[], [])

private unsafe def checkExprsImpl (seen : IO.Ref (Std.HashSet USize)) (roots : Array Expr) :
    IO (Option String) := do
  let mut stack : Array (Expr × Bool) := roots.map fun e => (e, false)
  while true do
    let some (e, expanded) := stack.back? | break
    stack := stack.pop
    let k := ptrAddrUnsafe e
    if (← seen.get).contains k then continue
    if !expanded then
      stack := stack.push (e, true)
      for c in exprChildren e do stack := stack.push (c, false)
      continue
    let (names, levels) := exprLeaves e
    for n in names do
      if !(← checkNameImpl seen n) then return some s!"name '{n}' has a forged hash"
    for l in levels do
      if !(← checkLevelImpl seen l) then return some "a universe level has forged cached data"
    match expectedExprData e with
    | none => return some "a free variable or metavariable"
    | some d => if exprWord e.data != exprWord d then return some "an expression with forged cached data"
    seen.modify (·.insert k)
  return none

/-- Names and expressions of one constant whose cached data the kernel may rely on. -/
private def constantParts (ci : ConstantInfo) : Array Name × Array Expr :=
  let names := #[ci.name] ++ ci.levelParams.toArray
  match ci with
  | .defnInfo d => (names ++ d.all.toArray, #[d.type, d.value])
  | .thmInfo t => (names ++ t.all.toArray, #[t.type, t.value])
  | .opaqueInfo o => (names ++ o.all.toArray, #[o.type, o.value])
  | .axiomInfo a => (names, #[a.type])
  | .inductInfo i => (names ++ i.all.toArray ++ i.ctors.toArray, #[i.type])
  | .ctorInfo c => (names.push c.induct, #[c.type])
  | .recInfo r => (names ++ r.all.toArray ++ r.rules.toArray.map (·.ctor), #[r.type] ++ r.rules.toArray.map (·.rhs))
  | .quotInfo q => (names, #[q.type])

private unsafe def checkModuleDataImpl (md : ModuleData) : IO (Option String) := do
  let seen ← IO.mkRef ({} : Std.HashSet USize)
  for imp in md.imports do
    if !(← checkNameImpl seen imp.module) then return some s!"module name '{imp.module}' has a forged hash"
  for n in md.constNames do
    if !(← checkNameImpl seen n) then return some s!"name '{n}' has a forged hash"
  for ci in md.constants do
    let (names, exprs) := constantParts ci
    for n in names do
      if !(← checkNameImpl seen n) then return some s!"name '{n}' has a forged hash"
    if let some err ← checkExprsImpl seen exprs then
      return some s!"constant '{ci.name}' contains {err}"
  return none

/-- `none` if every cached hash and flag in `md` is what Lean computes for it. -/
@[implemented_by checkModuleDataImpl]
private opaque checkModuleData (md : ModuleData) : IO (Option String)

/-- Whether the kernel's copy `k` of a constant is the record `c` the `.olean` gave.
Field by field: `ConstantInfo` has no `BEq` instance before Lean 4.36, nor do
`InductiveVal` and `QuotVal` on 4.16. Quotients never reach here (rejected earlier). -/
private def sameConstant : ConstantInfo → ConstantInfo → Bool
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .axiomInfo a, .axiomInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | .inductInfo a, .inductInfo b =>
    a.toConstantVal == b.toConstantVal && a.numParams == b.numParams &&
    a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
    a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe &&
    a.isReflexive == b.isReflexive
  | _, _ => false

/-- Names in the second stage of a constant map: those added after import. -/
private def addedNames (m : ConstMap) : NameSet :=
  m.foldStage2 (fun acc n _ => acc.insert n) {}

private def fail (msg : String) : IO UInt32 := do
  IO.eprintln msg
  return 1

def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error err => return (← fail err)

  -- Search path: toolchain first (cannot be shadowed), then trusted, then untrusted dirs.
  -- The trusted toolchain is the one running this script (`<sysroot>/bin/lean`), not
  -- whichever `lean` comes first on PATH: their .olean formats must match.
  let some sysroot := (← IO.appDir).parent
    | return (← fail "cannot determine the Lean toolchain directory")
  let sysLib ← IO.FS.realPath (sysroot / "lib" / "lean")
  -- `lean --run` resolves this script's own `import Lean` through LEAN_PATH, ahead of the
  -- toolchain, before `main` runs. A writable directory there could plant code in this
  -- process, so directories must come as `path=` options, which are searched afterwards.
  if let some lp ← IO.getEnv "LEAN_PATH" then
    if !lp.isEmpty then
      return (← fail "LEAN_PATH must not be set for the auditor; pass directories as path=DIR")
  let mut trustedPrefixes : Array String := #[sysLib.toString]
  for p in cfg.trustedPaths do
    try trustedPrefixes := trustedPrefixes.push (← IO.FS.realPath p).toString
    catch _ => return (← fail s!"trusted path does not exist: {p}")
  let sp : List System.FilePath :=
    [sysLib] ++ cfg.trustedPaths.toList.map System.FilePath.mk ++
    cfg.paths.toList.map System.FilePath.mk
  Lean.searchPathRef.set sp

  let modName := cfg.module.toName
  let isTrustedFile (olean : System.FilePath) : Bool :=
    trustedPrefixes.any (isUnder olean.toString ·)

  -- 1-2. Walk the import graph. Untrusted modules are read as data only.
  let mut trustedMods : Array Name := #[]
  let mut untrustedMods : Array (Name × ModuleData) := #[]
  let mut visited : NameSet := {}
  let mut todo : Array Name := #[modName]
  while !todo.isEmpty do
    let some m := todo.back? | break
    todo := todo.pop
    if visited.contains m then continue
    visited := visited.insert m
    let olean ← try IO.FS.realPath (← findOLean m)
      catch e => return (← fail s!"cannot find the .olean of module '{m}': {e}")
    if isTrustedFile olean then
      trustedMods := trustedMods.push m
      continue
    for ext in [".server", ".private"] do
      if ← System.FilePath.pathExists ⟨olean.toString ++ ext⟩ then
        return (← fail s!"module '{m}' is a module-system (`module`) file; untrusted modules must be ordinary Lean files")
    let (md, _region) ← try readModuleData olean
      catch e => return (← fail s!"cannot read the .olean of module '{m}': {e}")
    -- Before anything hashes or inspects these objects (see "Cached data" above).
    if let some err ← checkModuleData md then
      return (← fail s!"module '{m}' was not written by Lean: {err}")
    untrustedMods := untrustedMods.push (m, md)
    todo := todo ++ md.imports.map (·.module)

  if cfg.requireUntrusted && trustedMods.contains modName then
    return (← fail s!"module '{cfg.module}' resolves to a trusted path, not to the compiled candidate")

  -- A candidate must import `Init` from the toolchain. Otherwise a `prelude` file can
  -- declare its own constants under core names such as `propext` or `Eq`.
  if !untrustedMods.isEmpty && !trustedMods.contains `Init then
    return (← fail "candidate does not import the toolchain's Init (prelude files are not accepted)")

  -- 3. The trusted base: trusted modules only, each loaded from a trusted path.
  let base ← try importModules (trustedMods.map fun m => { module := m }) {}
    catch e => return (← fail s!"failed to import trusted base modules: {e}")
  for m in base.header.moduleNames do
    let olean ← IO.FS.realPath (← findOLean m)
    if !isTrustedFile olean then
      return (← fail s!"trusted base module '{m}' was loaded from an untrusted path: {olean}")

  -- 4. Collect untrusted constants, checking the tables are what Lean would write.
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for (m, md) in untrustedMods do
    if md.constNames.size != md.constants.size then
      return (← fail s!"malformed .olean for module '{m}': constant table sizes differ")
    for n in md.constNames, ci in md.constants do
      if ci.name != n then
        return (← fail s!"malformed .olean for module '{m}': entry '{n}' holds constant '{ci.name}'")
      if newConstants.contains n then
        return (← fail s!"constant '{n}' is declared by more than one untrusted module")
      if base.contains n then
        return (← fail s!"untrusted module '{m}' redeclares '{n}', which the trusted environment already has")
      if let .quotInfo _ := ci then
        return (← fail s!"untrusted module '{m}' declares quotient primitive '{n}'")
      newConstants := newConstants.insert n ci

  -- Replay builds each inductive block from the entries its `all` and `ctors` lists name,
  -- so those lists must describe one consistent block, as Lean itself writes them.
  for (n, ci) in newConstants.toList do
    match ci with
    | .inductInfo iv =>
      if !iv.all.contains n then
        return (← fail s!"inductive '{n}' is missing from its own mutual block")
      for m in iv.all do
        match newConstants[m]? with
        | some (.inductInfo jv) =>
          if jv.all != iv.all then
            return (← fail s!"inductives '{n}' and '{m}' disagree about their mutual block")
        | _ => return (← fail s!"inductive '{n}' lists '{m}' in its mutual block, which is not an inductive declared with it")
      for c in iv.ctors do
        match newConstants[c]? with
        | some (.ctorInfo cv) =>
          if cv.induct != n then
            return (← fail s!"constructor '{c}' of '{n}' names a different inductive")
        | _ => return (← fail s!"inductive '{n}' lists '{c}' as a constructor, which is not one")
    | .ctorInfo cv =>
      match newConstants[cv.induct]? with
      | some (.inductInfo iv) =>
        if !iv.ctors.contains n then
          return (← fail s!"constructor '{n}' is not listed by its inductive '{cv.induct}'")
      | _ => return (← fail s!"constructor '{n}' belongs to '{cv.induct}', which is not an untrusted inductive")
    | _ => pure ()

  let kernelEnv ← try Lean.Environment.replay newConstants base
    catch e => return (← fail s!"kernel replay rejected the candidate: {e}")

  -- The kernel's environment must hold exactly the safe untrusted constants (replay skips
  -- unsafe and partial ones), each identical to its `.olean` record. Lookups use
  -- `constants.find?'`, which sees replayed constants on every supported toolchain.
  let mut untrustedNames : NameSet := {}
  for (n, c) in newConstants.toList do
    if c.isUnsafe || c.isPartial then continue
    untrustedNames := untrustedNames.insert n
    match kernelEnv.constants.find?' n with
    | some k =>
      if !sameConstant c k then
        return (← fail s!"constant '{n}' differs from what the kernel accepted")
    | none => return (← fail s!"constant '{n}' was not added by kernel replay")
  let baseAdded := addedNames base.constants
  for n in (addedNames kernelEnv.constants).toList do
    if !baseAdded.contains n && !untrustedNames.contains n then
      return (← fail s!"kernel replay added '{n}', which no untrusted module declares")

  let lookup : Name → Option ConstantInfo := fun n => kernelEnv.constants.find?' n

  let declName := cfg.declName.toName
  let some ci := lookup declName
    | return (← fail s!"declaration not found after kernel replay: {cfg.declName}")

  let rawAxioms := collectAxiomsIn lookup declName
  let axioms := sortedUniqueNames rawAxioms
  let candidateAxioms := sortedUniqueNames (rawAxioms.filter untrustedNames.contains)
  let rawDeps := ci.type.getUsedConstants ++ valueUsedConstants ci
  let directDeps := sortedUniqueNames rawDeps (exclude? := some declName)
  let containsSorry := rawAxioms.contains ``sorryAx || ci.type.hasSorry

  -- Display only. The environment has only trusted extensions (untrusted modules were
  -- read as data), so only toolchain delaborators run. Statement identity is decided
  -- by `type_repr` and the closure.
  let typeStr ← try
      let coreCtx : Core.Context := { fileName := "<audit>", fileMap := FileMap.ofString "" }
      let (fmt, _) ← ((PrettyPrinter.ppExpr ci.type).run' {}).toIO coreCtx { env := kernelEnv }
      pure fmt.pretty
    catch _ => pure (exprText ci.type)

  let holeNames := cfg.holes.foldl (fun s h => s.insert h.toName) ({} : NameSet)
  let holesJson := cfg.holes.map fun h =>
    match lookup h.toName with
    | some (.defnInfo d) =>
      match natLiteral? d.value with
      | some n => Json.mkObj [("name", Json.str h), ("kind", Json.str "def"),
                              ("literal", Json.bool true), ("value", Json.str (toString n))]
      | none => Json.mkObj [("name", Json.str h), ("kind", Json.str "def"),
                            ("literal", Json.bool false), ("value", Json.null)]
    | some other => Json.mkObj [("name", Json.str h), ("kind", Json.str (constKindStr other)),
                                ("literal", Json.bool false), ("value", Json.null)]
    | none => Json.mkObj [("name", Json.str h), ("kind", Json.str "missing"),
                          ("literal", Json.bool false), ("value", Json.null)]

  let mut fields : List (String × Json) := [
    ("name", Json.str declName.toString),
    ("kind", Json.str (constKindStr ci)),
    ("type", Json.str typeStr),
    ("type_repr", Json.str s!"{(levelsJson ci.levelParams).compress} {exprText ci.type}"),
    ("axioms", Json.arr (axioms.map Json.str)),
    ("candidate_axioms", Json.arr (candidateAxioms.map Json.str)),
    ("direct_deps", Json.arr (directDeps.map Json.str)),
    ("contains_sorry", Json.bool containsSorry),
    ("replayed", toJson newConstants.size),
    ("holes", Json.arr holesJson)
  ]
  if cfg.closure then
    let cl := statementClosure lookup untrustedNames holeNames ci
    fields := fields ++ [("closure", Json.arr (cl.map fun (n, e) =>
      Json.mkObj [("name", Json.str n), ("entry", e)]))]

  let obj := Json.mkObj fields
  match cfg.nonce? with
  | some tok => IO.println s!"OPEN_MATH_KIT_AUDIT {tok} {obj.compress}"
  | none => IO.println obj.compress
  return 0
