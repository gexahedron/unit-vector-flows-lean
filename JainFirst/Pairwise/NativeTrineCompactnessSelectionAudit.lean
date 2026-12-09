module

public import JainFirst.Pairwise.NativeTrineCompactnessSelection
import all JainFirst.Pairwise.NativeTrineCompactnessSelection
import Lean

/-! Exhaustive actual-origin/private/generated, public-interface and recursive Std3 audit. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeTrineCompactnessSelection, #[
      (`JainFirst.Pairwise.NativeTrineCompactnessSelection.SelectedIndexTwoChainAt, "definition"),
      (`JainFirst.Pairwise.NativeTrineCompactnessSelection.IndexTwoConcentrationAlternativeAt, "definition"),
      (`JainFirst.Pairwise.NativeTrineCompactnessSelection.selectedWeightOrder_with_originalPacket_and_trineCompactness, "theorem")])]
  unless scopes.size == 1 do
    throwError "Trine compactness selection must audit exactly one implementation origin"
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
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeTrineCompactnessSelection" then
      unless owners.contains imp.module do
        throwError m!"Imported trine compactness selection source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated trine compactness selection origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing trine compactness selection implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Trine compactness selection origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Trine compactness selection origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty trine compactness selection actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated trine compactness selection required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported trine compactness selection public head: {name}"
      if isPrivateName name then
        throwError m!"Required trine compactness selection head is private: {name}"
      unless names.contains name do
        throwError m!"Required trine compactness selection head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing trine compactness selection declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
      logInfo m!"TRINE_COMPACTNESS_SELECTION_PUBLIC_TYPE {name} : {info.type}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating trine compactness selection declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive trine compactness selection axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"TRINE_COMPACTNESS_SELECTION_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"TRINE_COMPACTNESS_SELECTION_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 3 do
    throwError "Trine compactness selection must audit exactly three required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"TRINE_COMPACTNESS_SELECTION_SUMMARY {summary.compress}"
