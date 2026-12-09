module

public import JainFirst.Pairwise.NativeCylindricalTestConfiguration
import all JainFirst.Pairwise.NativeCylindricalTestProfiles
import all JainFirst.Pairwise.NativeCylindricalTestConfiguration
import Lean

/-! Selected public axiom readouts and exhaustive declaration-origin audit for the
constructed planar profiles, complete shear, and actual native incidence.
This file is a draft strict-replay target; no axiom output has been claimed. -/

#print axioms JainFirst.Pairwise.exists_nativeCylindricalTestConfiguration

#print axioms JainFirst.Pairwise.NativeCylindricalTestWindow.outgoing_incidence

#print axioms JainFirst.Pairwise.NativeCylindricalTestWindow.incoming_incidence

#print axioms JainFirst.Pairwise.NativeCylindricalTestWindow.outgoing_incidence_with_remaining

#print axioms JainFirst.Pairwise.NativeCylindricalTestWindow.incoming_incidence_with_remaining

#print axioms JainFirst.Pairwise.cylindricalTestProfiles_complete_hamiltonian

#print axioms JainFirst.Pairwise.cylindricalTestComplexShear_one_graph

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.NativeCylindricalTestProfiles,
    `JainFirst.Pairwise.NativeCylindricalTestConfiguration]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Native test-curve audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native planar test configuration audit passed for {names.size} declarations."
