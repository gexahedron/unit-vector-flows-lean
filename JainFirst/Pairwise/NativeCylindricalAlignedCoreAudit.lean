module

public import JainFirst.Pairwise.NativeCylindricalAlignedReferences
public import JainFirst.Pairwise.NativeCylindricalAlignedSplitData
public import JainFirst.Pairwise.NativeCylindricalAlignedLower
public import JainFirst.Pairwise.NativeCylindricalAlignedSeed
public import JainFirst.Pairwise.NativeCylindricalAlignedFamily
public import JainFirst.Pairwise.NativeCylindricalAlignedReadback
public import JainFirst.Pairwise.NativeCylindricalAlignedWindow
public import JainFirst.Pairwise.NativeCylindricalAlignedWindowContinuation
public import JainFirst.Pairwise.NativeCylindricalAlignedFamilyVisits
public import JainFirst.Pairwise.NativeCylindricalAlignedFamilyUniversal
public import JainFirst.Pairwise.NativeCylindricalAlignedCongruence
import all JainFirst.Pairwise.NativeCylindricalAlignedReferences
import all JainFirst.Pairwise.NativeCylindricalAlignedSplitData
import all JainFirst.Pairwise.NativeCylindricalAlignedLower
import all JainFirst.Pairwise.NativeCylindricalAlignedSeed
import all JainFirst.Pairwise.NativeCylindricalAlignedFamily
import all JainFirst.Pairwise.NativeCylindricalAlignedReadback
import all JainFirst.Pairwise.NativeCylindricalAlignedWindow
import all JainFirst.Pairwise.NativeCylindricalAlignedWindowContinuation
import all JainFirst.Pairwise.NativeCylindricalAlignedFamilyVisits
import all JainFirst.Pairwise.NativeCylindricalAlignedFamilyUniversal
import all JainFirst.Pairwise.NativeCylindricalAlignedCongruence
import Lean

/-! Exhaustive actual-origin, public-export, declaration-kind and recursive
standard-axiom audit of the aligned cylindrical reference, construction and
family modules. All actual-origin declarations, including generated and private
ones, are checked. The explicit inventory also freezes the public API and its
actual owning modules. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalAlignedReferences, #[
      `JainFirst.Pairwise.NativeCylindricalOriginalEnds.AlignedEndReferences,
      `JainFirst.Pairwise.NativeCylindricalOriginalEnds.AlignedEndReferences.reference_lower_apply,
      `JainFirst.Pairwise.NativeCylindricalOriginalEnds.AlignedEndReferences.reference_upper_apply,
      `JainFirst.Pairwise.NativeCylindricalOriginalEnds.AlignedEndReferences.seed]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedSplitData, #[
      `JainFirst.Pairwise.NativeCylindricalAligned.originalReference,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalHeightData,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData_hamiltonian,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData_common_lower,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalLower,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData_freeze_zero,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualCompactEnds,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualCompactLower,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualCompactLower_compatible,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualCompactEnds_lower,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_hamiltonian,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_at_selected_end,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_at_moving_lower,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_moving_lower_intertwines,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_projected_strip_analyticAt,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData_upper]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedLower, #[
      `JainFirst.Pairwise.NativeCylindricalAligned.stripData_eq_of_hamiltonian_complexStructure,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData_lower_eq,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalLower_eq,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualCompactLower_eq,
      `JainFirst.Pairwise.NativeCylindricalAligned.heightData_eq_of_hamiltonian,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData_eq_of_hamiltonian,
      `JainFirst.Pairwise.NativeCylindricalAligned.originalHeightData_eq_of_reference_structures,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_eq_of_height_data,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_eq_of_reference_structures]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedSeed, #[
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_originalReference,
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_originalHeightData,
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_originalFinalData,
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_originalLower,
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_actualCompactEnds,
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_actualCompactLower,
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_actualSharedData,
      `JainFirst.Pairwise.NativeCylindricalAligned.seed_actualFamily]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedFamily, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.exists_actualFamily]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedReadback, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.hamiltonian_zero,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.exterior_J,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.hamiltonianVectorField_zero,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.projection_H,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.incoming_chord_protected,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.outgoing_chord_protected,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.at_end_neighborhood,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.at_selected_end,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.at_original_end,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.at_moving_lower,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.moving_lower_intertwines]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedWindow, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.window_exterior_J,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.strip_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.outgoing_strip_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.incoming_strip_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.moving_mem_commonWindow]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedWindowContinuation, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.domainContinuation_hamiltonian_zero,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.domainContinuation_exterior_J,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.domainContinuation_projection_H,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.domainContinuation_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.joiningContinuation_mem_commonWindow]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedFamilyVisits, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.exists_actualFamily_with_regular_visits]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedFamilyUniversal, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily.universal_surjective_of_fredholm]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedCongruence, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedCongruence.compactStructure_toEndomorphism_congr,
      `JainFirst.Pairwise.NativeCylindricalAlignedCongruence.edgeFirst_tangentEndomorphism_congr,
      `JainFirst.Pairwise.NativeCylindricalAlignedCongruence.compactData_tangentEndomorphism_congr,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_tangentEndomorphism_congr,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_tangentEndomorphism_congr_of_lower_eq,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_complexStructure_congr,
      `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData_tangentEndomorphism_congr_of_originalEnds])]
  unless owners.size == 11 do
    throwError "Aligned cylindrical core audit must have exactly eleven implementation owners"
  let requiredDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalOriginalEnds.AlignedEndReferences.seed,
    `JainFirst.Pairwise.NativeCylindricalAligned.originalReference,
    `JainFirst.Pairwise.NativeCylindricalAligned.originalHeightData,
    `JainFirst.Pairwise.NativeCylindricalAligned.originalFinalData,
    `JainFirst.Pairwise.NativeCylindricalAligned.originalLower,
    `JainFirst.Pairwise.NativeCylindricalAligned.actualCompactEnds,
    `JainFirst.Pairwise.NativeCylindricalAligned.actualCompactLower,
    `JainFirst.Pairwise.NativeCylindricalAligned.actualSharedData,
    `JainFirst.Pairwise.NativeCylindricalAlignedAdmissible.ActualFamily]
  let requiredStructures : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalOriginalEnds.AlignedEndReferences]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate aligned cylindrical core owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing aligned cylindrical core implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Aligned cylindrical core owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Aligned cylindrical core owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty aligned cylindrical core actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate aligned cylindrical core required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported aligned cylindrical core public head: {name}"
      if isPrivateName name then
        throwError m!"Aligned cylindrical core required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Aligned cylindrical core public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.defnInfo _) =>
        unless requiredDefinitions.contains name do
          throwError m!"Required theorem was replaced by a definition: {name}"
      | some (.thmInfo _) =>
        if requiredDefinitions.contains name || requiredStructures.contains name then
          throwError m!"Required data declaration was replaced by a theorem: {name}"
      | some (.inductInfo _) =>
        unless requiredStructures.contains name && isStructure fullEnv name do
          throwError m!"Unexpected inductive declaration for required public head: {name}"
      | _ => throwError m!"Unexpected declaration kind for required public head: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive aligned cylindrical core axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ALIGNED_CYLINDRICAL_CORE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ALIGNED_CYLINDRICAL_CORE_ORIGIN {summary.compress}"
  unless seenRequired.size == 72 do
    throwError "Aligned cylindrical core audit must check exactly 72 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ALIGNED_CYLINDRICAL_CORE_SUMMARY {summary.compress}"
