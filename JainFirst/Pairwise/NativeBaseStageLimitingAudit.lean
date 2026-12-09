module

public import JainFirst.Pairwise.NativeBaseStageLimitingConservation
import all JainFirst.Pairwise.NativeBaseStageLimitingConservation
public import JainFirst.Pairwise.NativeBaseStageLimitingEnergyBound
import all JainFirst.Pairwise.NativeBaseStageLimitingEnergyBound
public import JainFirst.Pairwise.NativeBaseStageLimitingFredholm
import all JainFirst.Pairwise.NativeBaseStageLimitingFredholm
public import JainFirst.Pairwise.NativeBaseStageLimitingIndex
import all JainFirst.Pairwise.NativeBaseStageLimitingIndex
public import JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal
import all JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal
public import JainFirst.Pairwise.NativeBaseStageLimitingProfiles
import all JainFirst.Pairwise.NativeBaseStageLimitingProfiles
public import JainFirst.Pairwise.NativeBaseStageLimitingSection
import all JainFirst.Pairwise.NativeBaseStageLimitingSection
public import JainFirst.Pairwise.NativeBaseStageLimitingSelection
import all JainFirst.Pairwise.NativeBaseStageLimitingSelection
public import JainFirst.Pairwise.NativeAllStageLowDimConservation
import all JainFirst.Pairwise.NativeAllStageLowDimConservation
public import JainFirst.Pairwise.NativeAllStageLowDimConservationSelection
import all JainFirst.Pairwise.NativeAllStageLowDimConservationSelection
public import JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex
import all JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex
public import JainFirst.Pairwise.NativeAllStageRetainedConservation
import all JainFirst.Pairwise.NativeAllStageRetainedConservation
import Lean

/-! Exhaustive actual-origin, public-export, declaration-kind and recursive
standard-three-axiom audit of the original base and all-stage limiting
energy/class conservation construction, including the same retained product
index attachment. Every implementation declaration,
including generated and private declarations, is audited. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_lowDim_selected_conservation, `JainFirst.Pairwise.NativeBaseStageLimitingConservation, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_fixedIndex_uniform_energy_bound, `JainFirst.Pairwise.NativeBaseStageLimitingEnergyBound, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_orderedSelectedProfiles, `JainFirst.Pairwise.NativeBaseStageLimitingEnergyBound, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.baseStripNormalizedDerivative_fredholm_index, `JainFirst.Pairwise.NativeBaseStageLimitingFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.localSection_of_hasIndex, `JainFirst.Pairwise.NativeBaseStageLimitingFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.exists_product_native_indexedSection, `JainFirst.Pairwise.NativeBaseStageLimitingFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.localBaseStrip_energy, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_energy_eq_sum_local, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_nonstationary_iff_exists_local, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.baseIndex, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "definition"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.baseIndex_nonneg, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.baseIndex_pos, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.baseIndex_zero, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_energy_sub_sum_eq_pi_mul_index_defect, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_fixedIndex_energy_eq, `JainFirst.Pairwise.NativeBaseStageLimitingIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.LocalIndexSystem, `JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal, "structure"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.exists_localIndexSystem_cap, `JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.exists_originalPacket_localIndexSystem_cap, `JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_indexOne_selected_profiles_singleton, `JainFirst.Pairwise.NativeBaseStageLimitingProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_indexTwo_selected_profiles_critical, `JainFirst.Pairwise.NativeBaseStageLimitingProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_indexTwo_sequence_selected_profiles_critical, `JainFirst.Pairwise.NativeBaseStageLimitingProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.base_criticalBoundaryProfile_of_selected, `JainFirst.Pairwise.NativeBaseStageLimitingProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.exists_base_indexedSection, `JainFirst.Pairwise.NativeBaseStageLimitingSection, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.IndexedBaseSection, `JainFirst.Pairwise.NativeBaseStageLimitingSection, "structure"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.selectedBaseSection, `JainFirst.Pairwise.NativeBaseStageLimitingSection, "definition"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.selectedBaseSection_index, `JainFirst.Pairwise.NativeBaseStageLimitingSection, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.selectedWeightOrder_with_originalPacket_limitingIndex, `JainFirst.Pairwise.NativeBaseStageLimitingSelection, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.retainedAllStageIndex, `JainFirst.Pairwise.NativeAllStageLowDimConservation, "definition"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.retainedAllStageIndex_base, `JainFirst.Pairwise.NativeAllStageLowDimConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.retainedAllStageIndex_proper, `JainFirst.Pairwise.NativeAllStageLowDimConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.retainedAllStageIndex_base_actual, `JainFirst.Pairwise.NativeAllStageLowDimConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.allStage_lowDim_selected_conservation, `JainFirst.Pairwise.NativeAllStageLowDimConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.allStage_fixedIndex_uniform_energy_bound, `JainFirst.Pairwise.NativeAllStageLowDimConservationSelection, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.allStage_orderedSelectedProfiles, `JainFirst.Pairwise.NativeAllStageLowDimConservationSelection, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageLowDimConservation.allStage_lowDim_conservation, `JainFirst.Pairwise.NativeAllStageLowDimConservationSelection, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.LocalRelativeChainEnergyIndexAt.nativeIndex_unique, `JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.LocalIndexSystem.index_eq_nativeIndex, `JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.baseIndex_eq_retainedProductChoice_index, `JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.baseIndex_eq_retainedProductChoice_index_of_originalLocalPacket, `JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeBaseStageLimiting.selectedBaseSection_index_eq_retainedProductChoice_index, `JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.requiredAllStageIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "definition"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.requiredAllStageIndex_base, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.requiredAllStageIndex_proper, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.retainedAllStageIndex_eq_requiredAllStageIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.allStage_lowDim_selected_conservation_of_requiredIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.allStage_lowDim_conservation_of_requiredIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.selectedWeightOrder_with_originalPacket_retainedIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem")]
  unless required.size == 47 do
    throwError "Base/all-stage conservation required-head count mismatch"
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeBaseStageLimitingConservation,
    `JainFirst.Pairwise.NativeBaseStageLimitingEnergyBound,
    `JainFirst.Pairwise.NativeBaseStageLimitingFredholm,
    `JainFirst.Pairwise.NativeBaseStageLimitingIndex,
    `JainFirst.Pairwise.NativeBaseStageLimitingIndexLocal,
    `JainFirst.Pairwise.NativeBaseStageLimitingProfiles,
    `JainFirst.Pairwise.NativeBaseStageLimitingSection,
    `JainFirst.Pairwise.NativeBaseStageLimitingSelection,
    `JainFirst.Pairwise.NativeAllStageLowDimConservation,
    `JainFirst.Pairwise.NativeAllStageLowDimConservationSelection,
    `JainFirst.Pairwise.NativeBaseStageLimitingRetainedIndex,
    `JainFirst.Pairwise.NativeAllStageRetainedConservation]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing base/all-stage conservation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Base/all-stage conservation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Base/all-stage conservation owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty base/all-stage conservation actual-origin inventory: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, kind) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate base/all-stage conservation required head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported base/all-stage conservation public head: {name}"
      if isPrivateName name then
        throwError m!"Base/all-stage conservation required head is private: {name}"
      unless names.contains name do
        throwError m!"Base/all-stage conservation public head has the wrong actual owner: {name}"
      let actualKind := match fullEnv.find? name with
        | some (.thmInfo _) => "theorem"
        | some (.defnInfo _) => "definition"
        | some (.inductInfo _) => "structure"
        | _ => "other"
      unless actualKind == kind do
        throwError m!"Wrong declaration kind for {name}: expected {kind}, found {actualKind}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive base/all-stage conservation axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_BASE_ALL_STAGE_CONSERVATION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson ownerRequired.size)]
    logInfo m!"NATIVE_BASE_ALL_STAGE_CONSERVATION_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Base/all-stage conservation audit omitted required heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seen.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_BASE_ALL_STAGE_CONSERVATION_SUMMARY {summary.compress}"
