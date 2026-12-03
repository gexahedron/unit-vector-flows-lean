module

import JainFirst.Pairwise.NativeGraphSelectedBreakWeights
import all JainFirst.Floer.NativeStripPersistentProfile
import all JainFirst.Floer.NativeStripSelectedProfiles
import all JainFirst.Floer.NativeStripSelectedCuts
import all JainFirst.Floer.StripSelectedBodyEnergy
import all JainFirst.Floer.NativeStripSelectedNecks
import all JainFirst.Floer.NativeStripSelectedBreak
import all JainFirst.Floer.NativeStripSelectedConservation
import all JainFirst.Pairwise.NativeGraphSelectedBreakWeights
import Lean

/-- info: 'JainFirst.Floer.V4.exists_nativeStrip_profile_of_positive_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_nativeStrip_profile_of_positive_window

/-- info: 'JainFirst.Floer.V4.nativeProfileLocallyUniformOn_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeProfileLocallyUniformOn_subsequence

/-- info: 'JainFirst.Floer.V4.NativeSelectedStripProfile.subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.NativeSelectedStripProfile.subsequence

/-- info: 'JainFirst.Floer.V4.exists_nativeStrip_selected_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_nativeStrip_selected_profiles

/-- info: 'JainFirst.Floer.V4.NativeSelectedStripProfile.tendsto_straightened_fixed_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.NativeSelectedStripProfile.tendsto_straightened_fixed_slice

/-- info: 'JainFirst.Floer.V4.NativeSelectedStripProfile.eventually_physical_body_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.NativeSelectedStripProfile.eventually_physical_body_close

/-- info: 'JainFirst.Floer.V4.exists_nativeStrip_selected_movingCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_nativeStrip_selected_movingCuts

/-- info: 'JainFirst.Floer.V4.nativeStrip_local_mass_between_selected_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_local_mass_between_selected_cuts

/-- info: 'JainFirst.Floer.integral_strip_eq_seven_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.integral_strip_eq_seven_regions

/-- info: 'JainFirst.Floer.Strip.mass_affine_profileCore_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.mass_affine_profileCore_empty

/-- info: 'JainFirst.Floer.Strip.energy_eq_seven_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.energy_eq_seven_regions

/-- info: 'JainFirst.Floer.V4.nativeStrip_selected_two_level_neck_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_selected_two_level_neck_energy

/-- info: 'JainFirst.Floer.Strip.withEqualEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.withEqualEnds

/-- info: 'JainFirst.Floer.V4.exists_nativeStrip_selected_two_level_break' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_nativeStrip_selected_two_level_break

/-- info: 'JainFirst.Floer.Strip.polygonClass_eq_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.polygonClass_eq_of_map_eq

/-- info: 'JainFirst.Floer.V4.nativeStrip_selected_two_level_class_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_selected_two_level_class_energy

/-- info: 'JainFirst.Pairwise.GraphCoefficients.exists_actualStage_selected_strip_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.exists_actualStage_selected_strip_profiles

/-- info: 'JainFirst.Pairwise.GraphCoefficients.exists_simultaneous_actualStage_selected_strip_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.exists_simultaneous_actualStage_selected_strip_profiles

/-- info: 'JainFirst.Pairwise.GraphCoefficients.actualStage_selected_two_level_energy_and_unitMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.actualStage_selected_two_level_energy_and_unitMonomial

open Lean Elab Command

/-! Check private helpers and generated declarations as well as the public guards. -/
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.NativeStripPersistentProfile,
    `JainFirst.Floer.NativeStripSelectedProfiles,
    `JainFirst.Floer.NativeStripSelectedCuts,
    `JainFirst.Floer.StripSelectedBodyEnergy,
    `JainFirst.Floer.NativeStripSelectedNecks,
    `JainFirst.Floer.NativeStripSelectedBreak,
    `JainFirst.Floer.NativeStripSelectedConservation,
    `JainFirst.Pairwise.NativeGraphSelectedBreakWeights]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Selected profile module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Selected profile audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Selected graph-strip profile axiom audit passed for {names.size} declarations."
