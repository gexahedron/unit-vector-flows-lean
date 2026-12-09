module

public import JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
import all JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
import Lean

/-! Exhaustive actual-origin and exported-theorem audit for the actual
index and physical energy of all original isolated selected-stage orbits. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
  let required : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedStageQuotient.selectedStage_index_one_of_isolated,
    `JainFirst.Pairwise.NativeSelectedStageQuotient.retainedRegular_selectedStage_isolated_iff_index_one,
    `JainFirst.Pairwise.NativeSelectedStageQuotient.retainedRegular_selectedStage_isolated_uniform_energy_bound,
    `JainFirst.Pairwise.NativeSelectedStageQuotient.retainedRegular_selectedStage_isolated_quotient_uniform_energy_bound,
    `JainFirst.Pairwise.NativeSelectedStageQuotient.retainedRegular_selectedStage_isolated_energy_eq]
  unless required.size == 5 do
    throwError "Selected-stage isolated-index audit must require exactly five public theorems"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing selected-stage isolated-index implementation owner"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Selected-stage isolated-index owner must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Selected-stage isolated-index owner must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Selected-stage isolated-index actual-origin inventory is empty"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenRequired : Array Name := #[]
  for name in required do
    if seenRequired.contains name then
      throwError m!"Duplicate selected-stage isolated-index public theorem: {name}"
    seenRequired := seenRequired.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported selected-stage isolated-index public theorem: {name}"
    if isPrivateName name then
      throwError m!"Required selected-stage isolated-index theorem is private: {name}"
    unless names.contains name do
      throwError m!"Required selected-stage isolated-index theorem has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError m!"Required selected-stage isolated-index declaration is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive selected-stage isolated-index axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf (fullEnv.find? name).get!)),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (required.contains name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"SELECTED_STAGE_ISOLATED_INDEX_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson required.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"SELECTED_STAGE_ISOLATED_INDEX_ORIGIN {summary.compress}"
