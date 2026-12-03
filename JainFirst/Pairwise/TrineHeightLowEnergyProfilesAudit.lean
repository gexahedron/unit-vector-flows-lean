module

public import JainFirst.Pairwise.TrineHeightLowEnergyProfiles
import all JainFirst.Pairwise.TrineHeightSelectedBubbleFree
import all JainFirst.Pairwise.TrineHeightLowEnergyProfiles
import Lean

/-! Audit actual interior concentration exclusion and the resulting
finite low-energy trine profile chains, including private declarations. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_sphere_of_interior_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_sphere_of_interior_concentration

/-- info: 'JainFirst.Pairwise.TrineAmbient.not_trine_interior_concentration_of_energy_lt_four_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.not_trine_interior_concentration_of_energy_lt_four_pi

/-- info: 'JainFirst.Pairwise.TrineAmbient.not_trine_concentration_of_energy_lt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.not_trine_concentration_of_energy_lt_two_pi

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_concentration_eq_empty_of_energy_lt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_concentration_eq_empty_of_energy_lt_two_pi

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_lowEnergy_profile_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_lowEnergy_profile_chain

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightSelectedBubbleFree,
    `JainFirst.Pairwise.TrineHeightLowEnergyProfiles]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trine low-energy-profile audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"Trine low-energy-profile audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Trine low-energy-profile audit passed for {names.size} declarations."
