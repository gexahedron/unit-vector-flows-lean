module

public import JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain
import all JainFirst.Pairwise.TrineConcentrationBudget
import all JainFirst.Pairwise.TrineConcentrationBudgetInterior
import all JainFirst.Pairwise.TrineConcentrationBudgetFinite
import all JainFirst.Pairwise.TrineHeightSelectedConcentrationBudget
import all JainFirst.Pairwise.TrineHeightSelectedEndpoints
import all JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain
import Lean

/-! Exhaustive origin audit of sharp original-density concentration costs,
the joint selected-profile budget and endpoint matching with concentration. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trine_boundary_concentration_eventually_local_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trine_boundary_concentration_eventually_local_mass

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_sphere_of_interior_concentration_local_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_sphere_of_interior_concentration_local_mass

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfiles_sum_energy_add_sum_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfiles_sum_energy_add_sum_cost_le

/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_selected_finite_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_selected_finite_endpoints

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_profile_chain_with_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_profile_chain_with_concentration

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineConcentrationBudget,
    `JainFirst.Pairwise.TrineConcentrationBudgetInterior,
    `JainFirst.Pairwise.TrineConcentrationBudgetFinite,
    `JainFirst.Pairwise.TrineHeightSelectedConcentrationBudget,
    `JainFirst.Pairwise.TrineHeightSelectedEndpoints,
    `JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trine concentration budget audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"Trine concentration budget audit found no declarations in {moduleName}"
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
    logInfo m!"TRINE_CONCENTRATION_BUDGET48_AXIOMS {row.compress}"
  logInfo m!"Actual trine concentration budget audit passed for {names.size} declarations."
