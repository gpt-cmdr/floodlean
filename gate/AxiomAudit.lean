/-
FloodLean whole-library axiom allowlist and non-vacuity witness audit.
Run from a domain Lake project root:
  lake env lean --run ../../gate/AxiomAudit.lean <LeanLibName>
Exit codes: 0 pass, 1 violation, 2 setup error.

* Imports every `.lean` file found under `<LeanLibName>/`, so no module can escape the audit.
* Allowlist, not denylist: any axiom outside `[propext, Classical.choice, Quot.sound]` fails,
  catching `sorryAx`, user axioms, and `*._native.*` axioms from `native_decide`/`bv_decide`.
* Every `theorem bundle witness` triple in `spec/headline.txt` must name existing declarations;
  the theorem statement must reference the bundle, and the witness must inhabit `∃ .., bundle ..`.
-/
import Lean

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

partial def modulesUnder (dir : System.FilePath) (pfx : Name) : IO (Array Name) := do
  let mut out := #[]
  for e in (← dir.readDir) do
    if (← e.path.isDir) then
      out := out ++ (← modulesUnder e.path (pfx.str e.fileName))
    else if e.path.extension == some "lean" then
      out := out.push (pfx.str (e.path.fileStem.getD ""))
  return out

/-- True iff `e` is `∃ ..., B args` or `∃ ..., B args ∧ _`: the bundle is inhabited. -/
partial def inhabitsBundle (b : Name) (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``Exists, #[_, .lam _ _ body _]) => inhabitsBundle b body
  | (``And, #[p, _]) => p.getAppFn.isConstOf b
  | _ => e.getAppFn.isConstOf b

def audit (libName : String) (specLines : List String) : CoreM Nat := do
  let env ← getEnv
  let targets : Array Name := env.constants.map₁.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if (Name.mkSimple libName).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push name
      else acc
    | none => acc
  let mut failures := 0
  if targets.isEmpty then
    IO.eprintln s!"FAIL: no declarations to audit under {libName}"
    return 1
  for name in targets do
    let extra := (← collectAxioms name).filter fun a => !allowedAxioms.contains a
    unless extra.isEmpty do
      failures := failures + 1
      IO.eprintln s!"FAIL axioms: {name} uses {extra.toList}"
  let mut checked := 0
  for line in specLines do
    match (line.splitOn " ").filter (· != "") with
    | [] => pure ()
    | [thm, bundle, witness] =>
      checked := checked + 1
      let (t, b, w) := (thm.toName, bundle.toName, witness.toName)
      match env.find? t, env.find? b, env.find? w with
      | some ti, some _, some wi =>
        unless ti.type.getUsedConstants.contains b do
          failures := failures + 1
          IO.eprintln s!"FAIL spec: {t} does not assume {b}"
        unless wi.type.isAppOf ``Exists && inhabitsBundle b wi.type do
          failures := failures + 1
          IO.eprintln s!"FAIL spec: {w} must have the form ∃ .., {b} .. (∧ non-degeneracy)"
      | _, _, _ =>
        failures := failures + 1
        IO.eprintln s!"FAIL spec: missing declaration on line '{line}'"
    | _ =>
      failures := failures + 1
      IO.eprintln s!"FAIL spec: malformed line '{line}'"
  if checked == 0 then
    failures := failures + 1
    IO.eprintln "FAIL spec: spec/headline.txt lists no theorems"
  IO.println s!"audited {targets.size} declarations in {libName}, {checked} headline theorems, {failures} failures"
  return failures

unsafe def main (args : List String) : IO UInt32 := do
  let some libName := args.head?
    | do
      IO.eprintln "Usage: lake env lean --run AxiomAudit.lean <LeanLibName>"
      return 2
  initSearchPath (← findSysroot)
  let mods ← modulesUnder libName (Name.mkSimple libName)
  if mods.isEmpty then
    IO.eprintln s!"no .lean files under {libName}/"
    return 2
  let specLines := ((← IO.FS.readFile "spec/headline.txt").splitOn "\n").map (·.trimAscii.toString)
    |>.filter fun l => !l.startsWith "#"
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let (failures, _) ← (audit libName specLines).toIO ctx { env }
  return if failures == 0 then 0 else 1
