module

public import JainFirst.Pairwise.TrineHeightClosedChainIndex
import all JainFirst.Pairwise.TrineSpatialClosedChainThom
import all JainFirst.Pairwise.TrineSpatialClosedChainThomGeometry
import all JainFirst.Pairwise.TrineHeightClosedChainIndex
import Lean

/-! Exhaustive declaration audit of the actual closed-chain energy-index calibration. -/

/-- info: 'JainFirst.Pairwise.TrineThomChain.closedLabelledThomWinding_signedSquare_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineThomChain.closedLabelledThomWinding_signedSquare_sum

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_closedChain_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_closedChain_energy

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_closedChain_energy_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_closedChain_energy_index

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialClosedChainThom,
    `JainFirst.Pairwise.TrineSpatialClosedChainThomGeometry,
    `JainFirst.Pairwise.TrineHeightClosedChainIndex]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Closed-chain index audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Closed-chain index audit found no declarations"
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
    logInfo m!"TRINE_CLOSED_CHAIN_INDEX48_AXIOMS {row.compress}"
  logInfo m!"Actual closed-chain energy-index audit passed for {names.size} declarations."
