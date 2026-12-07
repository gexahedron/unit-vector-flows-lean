module

public import JainFirst.Unconditional.NativeTrineEquationPassage.Main
public import JainFirst.Unconditional.NativeTrineEquationPassage.Consumer
import all JainFirst.Unconditional.NativeTrineEquationPassage.Main
import all JainFirst.Unconditional.NativeTrineEquationPassage.Consumer
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of local-S equation passage

All declarations actually originating in the two implementation modules
are enumerated from the environment, including private declarations,
generated proofs and local instances. Each of the four manually named
public theorems must have its exact implementation origin, remain public
and remain a theorem. Recursive axiom dependencies are restricted to
`propext`, `Classical.choice` and `Quot.sound`.

This audit checks source ownership and axioms. The independent mathematical
review must also compare `retained_principalEquationPassage` with the
original action and the existing definition of `PrincipalLimit`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.NativeTrineEquationPassage.Main, #[
      (`JainFirst.Unconditional.NativeTrineEquationPassage.smallEnergyGradient, "theorem"),
      (`JainFirst.Unconditional.NativeTrineEquationPassage.equationPassageAt, "theorem")]),
    (`JainFirst.Unconditional.NativeTrineEquationPassage.Consumer, #[
      (`JainFirst.Unconditional.NativeTrineEquationPassage.retained_equationPassageAt, "theorem"),
      (`JainFirst.Unconditional.NativeTrineEquationPassage.retained_principalEquationPassage,
        "theorem")])]
  unless scopes.size == 2 do
    throwError "Local-S equation passage must audit exactly two implementation origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeTrineEquationPassage." then
      unless owners.contains imp.module do
        throwError m!"Imported local-S equation-passage source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated local-S equation-passage origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing local-S equation-passage implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Local-S equation-passage origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Local-S equation-passage origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty local-S equation-passage actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated local-S equation-passage required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported local-S equation-passage public head: {name}"
      if isPrivateName name then
        throwError m!"Required local-S equation-passage head is private: {name}"
      unless names.contains name do
        throwError m!"Required local-S equation-passage head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing local-S equation-passage declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating local-S equation-passage declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive local-S equation-passage axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_TRINE_EQUATION_PASSAGE_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_TRINE_EQUATION_PASSAGE_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 4 do
    throwError "Local-S equation passage must audit exactly four required public theorems"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_TRINE_EQUATION_PASSAGE_SUMMARY {summary.compress}"
