module

public import JainFirst.Native.StripAnalysis.StripInvertibleWeightNeighborhood
import all JainFirst.Native.StripAnalysis.StripInvertibleWeightNeighborhood
public import JainFirst.Pairwise.NativeSelectedStageEnergyDegree
import all JainFirst.Pairwise.NativeSelectedStageEnergyDegree
public import JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergyEuclidean
import all JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergyEuclidean
public import JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy
import all JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy
import Lean

/-! Exhaustive actual-origin and exported-head audit of the selected-stage
fixed-index energy construction and its three supporting implementations.
Private and generated implementation declarations are included; recursive
axioms are restricted to the standard three. Source and artifact hashes are
bound externally. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let expected : Array (Name × Array Name) := #[
    (`JainFirst.Native.StripAnalysis.StripInvertibleWeightNeighborhood, #[
      `JainFirst.Native.StripAnalysis.exists_stripJetOperator_invertible_weight_neighborhood,
      `JainFirst.Native.StripAnalysis.exists_stripConstantPrincipal_invertible_larger_interval]),
    (`JainFirst.Pairwise.NativeSelectedStageEnergyDegree, #[
      `JainFirst.Pairwise.nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree]),
    (`JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergyEuclidean, #[
      `JainFirst.Pairwise.exists_nativeSelectedStageFixedIndexEnergy_euclidean]),
    (`JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy, #[
      `JainFirst.Pairwise.nativeSelectedStage_selectedSection_index_sub_eq_maslov,
      `JainFirst.Pairwise.nativeSelectedStage_energy_sub_eq_pi_mul_selectedSection_index_sub,
      `JainFirst.Pairwise.nativeSelectedStage_fixedIndex_energy_eq,
      `JainFirst.Pairwise.nativeSelectedStage_chart_fixedIndex_energy_eq])]
  unless expected.size == 4 do
    throwError "Fixed-index energy audit must check exactly four implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate fixed-index energy implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Fixed-index energy owner has no required exported theorem heads: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing fixed-index energy implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Fixed-index energy owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Fixed-index energy owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Fixed-index energy actual-origin inventory is empty: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate fixed-index energy public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported fixed-index energy public head: {name}"
      if isPrivateName name then
        throwError m!"Required fixed-index energy head is private: {name}"
      unless names.contains name do
        throwError m!"Required fixed-index energy head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required fixed-index energy head is not a theorem: {name}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive fixed-index energy axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"FIXED_INDEX_ENERGY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"FIXED_INDEX_ENERGY_ORIGIN {summary.compress}"
