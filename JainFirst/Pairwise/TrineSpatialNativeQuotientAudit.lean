module

public import JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart
import all JainFirst.Pairwise.TrineSpatialNativeRecoveryVelocity
import all JainFirst.Pairwise.TrineSpatialNativeShiftDerivative
import all JainFirst.Pairwise.TrineSpatialNativeShiftOrbit
import all JainFirst.Pairwise.TrineSpatialNativeOpenPhaseChart
import all JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart
import Lean

/-! Audit the actual weighted translation and original native quotient charts,
including all private and generated declarations of the five implementation modules. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialNativeRecovery_velocity_eq_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialNativeRecovery_velocity_eq_frame

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeShiftDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeShiftDerivative

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeShiftOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeShiftOrbit

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNative_openPhaseChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNative_openPhaseChart

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNative_realizedStripChart_of_centerRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNative_realizedStripChart_of_centerRegular

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialNativeRecoveryVelocity,
    `JainFirst.Pairwise.TrineSpatialNativeShiftDerivative,
    `JainFirst.Pairwise.TrineSpatialNativeShiftOrbit,
    `JainFirst.Pairwise.TrineSpatialNativeOpenPhaseChart,
    `JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native trine quotient audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"Native trine quotient audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native trine quotient audit passed for {names.size} declarations."
