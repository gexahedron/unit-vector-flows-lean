module

public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
import all JainFirst.Pairwise.TrineKleinHilbertHeightFamily
import all JainFirst.Pairwise.TrineKleinHilbertHeightJointCenter
import all JainFirst.Pairwise.TrineKleinHilbertHeightRegularSelection
import all JainFirst.Pairwise.TrineKleinHilbertHeightRegularData
import all JainFirst.Pairwise.TrineHeightFamilyParity
import all JainFirst.Pairwise.TrineKleinHilbertHeightParity
import all JainFirst.Pairwise.TrineKleinHilbertHeightStationary
import Lean

/-! Audit the actual family, its retained joint centres and fixed-weight
selection, including every private and generated declaration. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeightFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeightFamily

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily.jointCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily.jointCenter

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_regularStrips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_regularStrips

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_isolated_energy_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_isolated_energy_degree

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_isolated_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_isolated_parity

/-- info: 'JainFirst.Pairwise.TrineAmbient.nativeHeightIsolated_isEmpty_of_same_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.nativeHeightIsolated_isEmpty_of_same_degree

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData_with_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData_with_parity

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily.roundBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily.roundBoundary

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData_with_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData_with_stationary

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineKleinHilbertHeightFamily,
    `JainFirst.Pairwise.TrineKleinHilbertHeightJointCenter,
    `JainFirst.Pairwise.TrineKleinHilbertHeightRegularSelection,
    `JainFirst.Pairwise.TrineKleinHilbertHeightRegularData,
    `JainFirst.Pairwise.TrineHeightFamilyParity,
    `JainFirst.Pairwise.TrineKleinHilbertHeightParity,
    `JainFirst.Pairwise.TrineKleinHilbertHeightStationary]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"First-height family audit did not import {moduleName}"
  if names.isEmpty then
    throwError m!"First-height family audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"First-height family and fixed-weight selection audit passed for {names.size} declarations."
