module

public import JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import all JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import Lean

/-! Exhaustive audit of convergence in the actual native strip and quotient topologies. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_singleSelected_tendsto_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_singleSelected_tendsto_map

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_singleSelected_tendsto_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_singleSelected_tendsto_quotient

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Single-profile convergence audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Single-profile convergence audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_SINGLE_SELECTED_CONVERGENCE_AXIOMS {row.compress}"
  logInfo m!"Single-profile native convergence audit passed for {names.size} declarations."
