module

import all JainFirst.Floer.FiniteStripPathSewing
import all JainFirst.Floer.FiniteStripPieceClock
import all JainFirst.Floer.FiniteStripSelectedMass
import all JainFirst.Floer.NativeStripFiniteNeckEnergy
import all JainFirst.Floer.NativeStripFiniteNeckCloseness
import all JainFirst.Floer.FiniteStripSewnClass
import all JainFirst.Floer.FiniteStripPhysicalSewnClass
import all JainFirst.Floer.NativeStripFiniteSelectedConservation
import all JainFirst.Floer.NativeStripEmptySelected
import all JainFirst.Pairwise.NativeGraphFiniteSelectedBreakWeights
import Lean

/-- info: 'JainFirst.Floer.sewFinitePaths_point_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.sewFinitePaths_point_pair

/-- info: 'JainFirst.Floer.signedSquareClass_sewFinitePaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.signedSquareClass_sewFinitePaths

/-- info: 'JainFirst.Floer.exists_pieceClock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_pieceClock

/-- info: 'JainFirst.Floer.exists_comparison_pieceClock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_comparison_pieceClock

/-- info: 'JainFirst.Floer.integral_strip_eq_finite_body_gap_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.integral_strip_eq_finite_body_gap_sum

/-- info: 'JainFirst.Floer.Strip.energy_eq_finite_body_gap_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.energy_eq_finite_body_gap_sum

/-- info: 'JainFirst.Floer.Strip.left_tail_mass_eq_add_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.left_tail_mass_eq_add_gap

/-- info: 'JainFirst.Floer.Strip.right_tail_mass_eq_gap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.right_tail_mass_eq_gap_add

/-- info: 'JainFirst.Floer.Strip.exists_pos_polygonClass_eq_sum_of_close_sewn_clocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.exists_pos_polygonClass_eq_sum_of_close_sewn_clocks

/-- info: 'JainFirst.Floer.Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks

/-- info: 'JainFirst.Floer.V4.nativeStrip_selected_finite_neck_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_selected_finite_neck_energy

/-- info: 'JainFirst.Floer.V4.inverse_flow_width_on_compact_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.inverse_flow_width_on_compact_neck

/-- info: 'JainFirst.Floer.V4.nativeStrip_selected_finite_neck_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_selected_finite_neck_close

/-- info: 'JainFirst.Floer.V4.exists_nativeStrip_selected_finite_class_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_nativeStrip_selected_finite_class_energy

/-- info: 'JainFirst.Floer.V4.nativeStrip_selected_finite_class_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_selected_finite_class_energy

/-- info: 'JainFirst.Floer.V4.nativeStrip_selected_empty_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.nativeStrip_selected_empty_stationary

/-- info: 'JainFirst.Pairwise.GraphCoefficients.actualStage_selected_finite_energy_and_unitMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.actualStage_selected_finite_energy_and_unitMonomial

/-- info: 'JainFirst.Pairwise.GraphCoefficients.exists_actualStage_selected_finite_weighted_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.exists_actualStage_selected_finite_weighted_profiles

open Lean Elab Command

/-! Check private helpers and generated declarations as well as the public guards. -/
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.FiniteStripPathSewing,
    `JainFirst.Floer.FiniteStripPieceClock,
    `JainFirst.Floer.FiniteStripSelectedMass,
    `JainFirst.Floer.NativeStripFiniteNeckEnergy,
    `JainFirst.Floer.NativeStripFiniteNeckCloseness,
    `JainFirst.Floer.FiniteStripSewnClass,
    `JainFirst.Floer.FiniteStripPhysicalSewnClass,
    `JainFirst.Floer.NativeStripFiniteSelectedConservation,
    `JainFirst.Floer.NativeStripEmptySelected,
    `JainFirst.Pairwise.NativeGraphFiniteSelectedBreakWeights]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Finite selected profile module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Finite selected profile audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Finite selected graph-strip profile axiom audit passed for {names.size} declarations."
