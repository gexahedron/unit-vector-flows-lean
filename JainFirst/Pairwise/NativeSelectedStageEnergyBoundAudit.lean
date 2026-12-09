module

public import JainFirst.Pairwise.NativeSelectedStageEnergyBound
import all JainFirst.Pairwise.NativeSelectedStageEnergyBound
import Lean

/-! Exhaustive actual-origin and exported-head audit of the selected-stage
fixed-index energy bounds. Private and generated implementation declarations
are included; recursive axioms are restricted to the standard three. Source
and artifact hashes are bound externally. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeSelectedStageEnergyBound
  let required : Array Name := #[
    `JainFirst.Pairwise.nativeSelectedStage_fixedIndex_energy_bound,
    `JainFirst.Pairwise.nativeSelectedStage_fixedIndex_uniform_energy_bound]
  unless required.size == 2 do
    throwError "Stage energy bound audit must check exactly two public theorem heads"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing stage energy bound implementation owner"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Stage energy bound owner must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Stage energy bound owner must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Stage energy bound actual-origin inventory is empty"
  let mut seen : Array Name := #[]
  for name in required do
    if seen.contains name then
      throwError m!"Duplicate stage energy bound public head: {name}"
    seen := seen.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported stage energy bound public head: {name}"
    if isPrivateName name then
      throwError m!"Required stage energy bound head is private: {name}"
    unless names.contains name do
      throwError m!"Required stage energy bound head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError m!"Required stage energy bound head is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive stage energy bound axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (required.contains name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"STAGE_ENERGY_BOUND_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"STAGE_ENERGY_BOUND_ORIGIN {summary.compress}"
