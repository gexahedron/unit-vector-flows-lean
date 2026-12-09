module

public import JainFirst.Pairwise.NativeSelectedStageBubbleClasses
public import JainFirst.Pairwise.NativeSelectedStageBubbleIndex
public import JainFirst.Pairwise.NativeSelectedStageBubbleGeometry
public import JainFirst.Pairwise.NativeSelectedStageBubbleExclusion
public import JainFirst.Pairwise.NativeSelectedStageBubbleEnergy
import all JainFirst.Pairwise.NativeSelectedStageBubbleClasses
import all JainFirst.Pairwise.NativeSelectedStageBubbleIndex
import all JainFirst.Pairwise.NativeSelectedStageBubbleGeometry
import all JainFirst.Pairwise.NativeSelectedStageBubbleExclusion
import all JainFirst.Pairwise.NativeSelectedStageBubbleEnergy
import Lean

/-! Exhaustive actual-origin and exported-head audit of the selected-stage
component index, physical bubble cost and one-principal exclusion theorems.
Private/generated declarations are included. Recursive axioms are restricted
to propext, Classical.choice and Quot.sound. Source/artifact hashes are bound
by the external strict-check receipts. This audit makes no extraction claim. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeSelectedStageBubbleClasses, #[
      `JainFirst.Pairwise.nativeSelectedStageBoundaryClosedClass_val,
      `JainFirst.Pairwise.nativeSelectedStageBoundaryClosedClass_maslov,
      `JainFirst.Pairwise.nativeSelectedStage_closedClass_eq_boundary_sum,
      `JainFirst.Pairwise.nativeSelectedStage_closedMaslov_eq_boundary_sum]),
    (`JainFirst.Pairwise.NativeSelectedStageBubbleIndex, #[
      `JainFirst.Pairwise.nativeSelectedStage_chart_index_nonneg,
      `JainFirst.Pairwise.nativeSelectedStage_chart_index_pos,
      `JainFirst.Pairwise.nativeSelectedStage_not_nonstationary_of_chart_index_nonpos,
      `JainFirst.Pairwise.nativeSelectedStage_chart_index_eq_principal_add_boundary_maslov]),
    (`JainFirst.Pairwise.NativeSelectedStageBubbleGeometry, #[
      `JainFirst.Pairwise.nativeSelectedStageBubbleComponent_area,
      `JainFirst.Pairwise.nativeSelectedStageBubbleComponent_area_nonneg,
      `JainFirst.Pairwise.nativeSelectedStageBubbleComponent_maslov_nonneg,
      `JainFirst.Pairwise.nativeSelectedStageBubbleSphere_four_le_maslov,
      `JainFirst.Pairwise.nativeSelectedStageBubbleComponent_two_le_maslov,
      `JainFirst.Pairwise.nativeSelectedStageBubbleComponent_maslov_zero_of_constant,
      `JainFirst.Pairwise.nativeSelectedStageBubbleComponent_maslov_zero_iff_constant,
      `JainFirst.Pairwise.nativeSelectedStageBubbleComponent_maslov_two_is_disc]),
    (`JainFirst.Pairwise.NativeSelectedStageBubbleExclusion, #[
      `JainFirst.Pairwise.nativeSelectedStage_bubble_family_index,
      `JainFirst.Pairwise.nativeSelectedStage_bubble_maslov_sum_le_two,
      `JainFirst.Pairwise.nativeSelectedStage_lowIndex_spheres_constant,
      `JainFirst.Pairwise.nativeSelectedStage_index_one_no_bubbles,
      `JainFirst.Pairwise.nativeSelectedStage_nonstationary_principal_no_bubbles,
      `JainFirst.Pairwise.nativeSelectedStage_bubble_forces_stationary_principal,
      `JainFirst.Pairwise.nativeSelectedStage_onePrincipal_bubble_classification]),
    (`JainFirst.Pairwise.NativeSelectedStageBubbleEnergy, #[
      `JainFirst.Pairwise.nativeSelectedStage_bubble_family_area,
      `JainFirst.Pairwise.nativeSelectedStage_chart_energy_sub_eq_pi_index_sub,
      `JainFirst.Pairwise.nativeSelectedStage_bubble_energy_index_budget,
      `JainFirst.Pairwise.nativeSelectedStage_energyBudget_index_one_no_bubbles,
      `JainFirst.Pairwise.nativeSelectedStage_energyBudget_nonstationary_no_bubbles,
      `JainFirst.Pairwise.nativeSelectedStage_energyBudget_spheres_constant,
      `JainFirst.Pairwise.nativeSelectedStage_energyBudget_bubble_forces_stationary,
      `JainFirst.Pairwise.nativeSelectedStage_energyBudget_bubble_forces_equal_ends,
      `JainFirst.Pairwise.nativeSelectedStage_energyBudget_saturates,
      `JainFirst.Pairwise.nativeSelectedStage_energyBudget_bubble_classification])]
  unless owners.size == 5 do
    throwError "Selected-stage bubble audit must have exactly five implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate selected-stage bubble owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing selected-stage bubble implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Selected-stage bubble owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Selected-stage bubble owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty selected-stage bubble actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate selected-stage bubble required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported selected-stage bubble public head: {name}"
      if isPrivateName name then
        throwError m!"Selected-stage bubble required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Selected-stage bubble public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required selected-stage bubble head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive selected-stage bubble axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"SELECTED_STAGE_BUBBLE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"SELECTED_STAGE_BUBBLE_ORIGIN {summary.compress}"
  unless seenRequired.size == 33 do
    throwError "Selected-stage bubble audit must check exactly 33 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"SELECTED_STAGE_BUBBLE_SUMMARY {summary.compress}"
