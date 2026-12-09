module

public import JainFirst.Pairwise.TrineHeightEnergyGap
import all JainFirst.Pairwise.TrineHeightEnergyGap
import Lean

/-! Exhaustive standard-axiom audit of the actual first-height energy gap. -/

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_nonstationary_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_nonstationary_energy_gap

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_moduli_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_moduli_energy_gap

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_energy_gap

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightEnergyGap
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Energy-gap audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Energy-gap audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual first-height energy-gap audit passed for {names.size} declarations."
