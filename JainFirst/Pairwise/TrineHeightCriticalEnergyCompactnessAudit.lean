module

public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessDisc
import all JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy
import all JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessBudget
import all JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness
import all JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessDisc
import Lean

/-! Exhaustive declaration audit of diagonal calibration and actual index-two concentration. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_stationary_index_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_stationary_index_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_diagonal_indexTwo_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_diagonal_indexTwo_energy

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfiles_criticalEnergy_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfiles_criticalEnergy_alternative

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_concentration_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_concentration_alternative

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.exists_physicalFirstDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.exists_physicalFirstDisc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy,
    `JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessBudget,
    `JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness,
    `JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessDisc]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Critical-energy audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Critical-energy audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let moduleName := env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_CRITICAL_ENERGY48_AXIOMS {row.compress}"
  logInfo m!"Actual critical-energy concentration audit passed for {names.size} declarations."
