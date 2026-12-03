module

import all JainFirst.Pairwise.TrineSpatialRelativeChainThom
import all JainFirst.Pairwise.TrineSpatialRelativeChainThomGeometry
import all JainFirst.Pairwise.TrineHeightRelativeChainIndex
import Lean

/-! Exhaustive origin-module audit, including private and generated declarations. -/

/-- info: 'JainFirst.Pairwise.TrineThomChain.closedLabelledThomWinding_signedSquare_sub_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineThomChain.closedLabelledThomWinding_signedSquare_sub_sum

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_relativeChain_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_relativeChain_energy

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_relativeChain_energy_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_relativeChain_energy_index

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialRelativeChainThom,
    `JainFirst.Pairwise.TrineSpatialRelativeChainThomGeometry,
    `JainFirst.Pairwise.TrineHeightRelativeChainIndex]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Origin-module audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Origin-module audit found no declarations"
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
    logInfo m!"TRINE_RELATIVE_CHAIN48_AXIOMS {row.compress}"
  logInfo m!"Origin-module audit passed for {names.size} declarations."
