module

public import JainFirst.Pairwise.NativeSelectedStageProfileMatching
public import JainFirst.Pairwise.NativeSelectedStageProfileNonempty
public import JainFirst.Pairwise.NativeSelectedStageMatchedProfiles
public import JainFirst.Pairwise.NativeSelectedStageConcentration
public import JainFirst.Pairwise.NativeSelectedStageConcentrationInterior
public import JainFirst.Pairwise.NativeSelectedStageConcentrationFinite
public import JainFirst.Pairwise.NativeSelectedStageConcentrationBudget
public import JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles
import all JainFirst.Pairwise.NativeSelectedStageProfileMatching
import all JainFirst.Pairwise.NativeSelectedStageProfileNonempty
import all JainFirst.Pairwise.NativeSelectedStageMatchedProfiles
import all JainFirst.Pairwise.NativeSelectedStageConcentration
import all JainFirst.Pairwise.NativeSelectedStageConcentrationInterior
import all JainFirst.Pairwise.NativeSelectedStageConcentrationFinite
import all JainFirst.Pairwise.NativeSelectedStageConcentrationBudget
import all JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles
import Lean

/-! Exhaustive actual-origin, exported-theorem and recursive standard-axiom
audit of the original ordinary-stage matching and physical concentration
budget constructions. Every private/generated declaration in all eight
implementation owners is inspected; source hashes are retained separately. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeSelectedStageProfileMatching, #[
      `JainFirst.Pairwise.ordinaryStage_chordInitial_discrete,
      `JainFirst.Pairwise.ordinaryStage_selected_profile_endpoints]),
    (`JainFirst.Pairwise.NativeSelectedStageProfileNonempty, #[
      `JainFirst.Pairwise.ordinaryStage_small_windows_eventually_stationary,
      `JainFirst.Pairwise.ordinaryStage_exhaustive_centres_nonempty,
      `JainFirst.Pairwise.ordinaryStage_selected_profile_nonstationary_of_concentration_empty]),
    (`JainFirst.Pairwise.NativeSelectedStageMatchedProfiles, #[
      `JainFirst.Pairwise.ordinaryStage_nonstationary_matched_profiles,
      `JainFirst.Pairwise.ordinaryStage_fixedIndex_nonstationary_matched_profiles]),
    (`JainFirst.Pairwise.NativeSelectedStageConcentration, #[
      `JainFirst.Pairwise.NativeStageConcentration.Concentrates.subsequence,
      `JainFirst.Pairwise.NativeStageConcentration.exists_physicalFirstBubble_of_concentration,
      `JainFirst.Pairwise.NativeStageConcentration.physicalFirstBubble_two_pi_le_area,
      `JainFirst.Pairwise.NativeStageConcentration.physicalFirstBubble_eventually_footprint_subset_ball,
      `JainFirst.Pairwise.NativeStageConcentration.physicalFirstBubble_area_le_eventual_local_mass,
      `JainFirst.Pairwise.NativeStageConcentration.boundary_concentration_eventually_local_mass]),
    (`JainFirst.Pairwise.NativeSelectedStageConcentrationInterior, #[
      `JainFirst.Pairwise.NativeStageConcentration.exists_sphere_of_interior_concentration_local_mass,
      `JainFirst.Pairwise.NativeStageConcentration.interior_concentration_eventually_local_mass,
      `JainFirst.Pairwise.NativeStageConcentration.cost_pos,
      `JainFirst.Pairwise.NativeStageConcentration.two_pi_le_cost,
      `JainFirst.Pairwise.NativeStageConcentration.concentration_eventually_local_mass]),
    (`JainFirst.Pairwise.NativeSelectedStageConcentrationFinite, #[
      `JainFirst.Pairwise.NativeStageConcentration.concentration_compact_mass_add_sum_cost_le_local_bound,
      `JainFirst.Pairwise.NativeStageConcentration.concentration_compact_mass_add_sum_cost_le,
      `JainFirst.Pairwise.NativeStageConcentration.concentration_sum_cost_le,
      `JainFirst.Pairwise.NativeStageConcentration.concentration_card_two_pi_le]),
    (`JainFirst.Pairwise.NativeSelectedStageConcentrationBudget, #[
      `JainFirst.Pairwise.NativeStageConcentration.selectedProfile_concentration,
      `JainFirst.Pairwise.NativeStageConcentration.selectedProfile_eventually_lt_windowMass,
      `JainFirst.Pairwise.NativeStageConcentration.selectedProfile_energy_add_sum_cost_le,
      `JainFirst.Pairwise.NativeStageConcentration.selectedProfiles_sum_energy_add_sum_cost_le,
      `JainFirst.Pairwise.NativeStageConcentration.selectedProfiles_ordered_sum_energy_add_sum_cost_le,
      `JainFirst.Pairwise.NativeStageConcentration.sum_cost_eq]),
    (`JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles, #[
      `JainFirst.Pairwise.NativeStageConcentration.ordinaryStage_ordered_profiles_matching_and_budget,
      `JainFirst.Pairwise.NativeStageConcentration.ordinaryStage_matched_profiles_with_budget,
      `JainFirst.Pairwise.NativeStageConcentration.ordinaryStage_fixedIndex_matched_profiles_with_budget])]
  unless owners.size == 8 do
    throwError "Selected-stage profile-budget audit must have exactly eight implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate selected-stage profile-budget owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing selected-stage profile-budget implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Selected-stage profile-budget owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Selected-stage profile-budget owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty selected-stage profile-budget actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate selected-stage profile-budget required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported selected-stage profile-budget public head: {name}"
      if isPrivateName name then
        throwError m!"Selected-stage profile-budget required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Selected-stage profile-budget public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required selected-stage profile-budget head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive selected-stage profile-budget axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"SELECTED_STAGE_PROFILE_BUDGET_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"SELECTED_STAGE_PROFILE_BUDGET_ORIGIN {summary.compress}"
  unless seenRequired.size == 31 do
    throwError "Selected-stage profile-budget audit must check exactly 31 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"SELECTED_STAGE_PROFILE_BUDGET_SUMMARY {summary.compress}"
