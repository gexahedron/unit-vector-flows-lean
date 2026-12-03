module

public import JainFirst.Pairwise.TrineHeightSelectedConservation
public import JainFirst.Pairwise.TrineHeightSelectedNonempty
import all JainFirst.Pairwise.TrineHeightSelectedProfiles
import all JainFirst.Pairwise.TrineHeightSelectedConservation
import all JainFirst.Pairwise.TrineHeightSelectedNonempty
import Lean

/-! Audit the actual first-height selected profiles, including all private
and generated declarations of the three implementation modules. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion_isometry

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion_isImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion_isImmersion

/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_chordInitial_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_chordInitial_discrete

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_selected_strip_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_selected_strip_profiles

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSquareNeighborhoodRetracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSquareNeighborhoodRetracts

/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_selected_finite_endpoints_energy_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_selected_finite_endpoints_energy_class

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_nonstationary_of_concentration_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_nonstationary_of_concentration_empty

/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_small_windows_eventually_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_small_windows_eventually_stationary

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_selected_strip_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_selected_strip_profiles

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightSelectedProfiles,
    `JainFirst.Pairwise.TrineHeightSelectedConservation,
    `JainFirst.Pairwise.TrineHeightSelectedNonempty]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trine selected-profile audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"Trine selected-profile audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Trine selected-profile audit passed for {names.size} declarations."
