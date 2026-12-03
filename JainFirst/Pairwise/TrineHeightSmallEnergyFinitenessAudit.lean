module

public import JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness
import all JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness
import Lean

/-! Exhaustive origin audit of the actual small-energy isolated-fibre
finiteness theorem and its generated declarations. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_smallEnergy_isolated_finite_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_smallEnergy_isolated_finite_of_gap

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_smallEnergy_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_smallEnergy_isolated_finite

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightIsolated_energy_sublevel_finite_of_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightIsolated_energy_sublevel_finite_of_global

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_smallEnergy_isolated_finite_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_smallEnergy_isolated_finite_of_gap

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Trine small-energy finiteness audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Trine small-energy finiteness audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Trine small-energy finiteness audit passed for {names.size} declarations."
