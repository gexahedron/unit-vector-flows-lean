module

public import JainFirst.Pairwise.TrineHeightSignedIndexAdditivity
import all JainFirst.Pairwise.TrineNativeThomChainClass
import all JainFirst.Pairwise.TrineSpatialCappedPhaseClass
import all JainFirst.Pairwise.TrineSpatialRoundPhasePrism
import all JainFirst.Pairwise.TrineSpatialGeometricIndexData
import all JainFirst.Pairwise.TrineSpatialGeometricChainWinding
import all JainFirst.Pairwise.TrineHeightSignedIndexAdditivity
import Lean

/-! Exhaustive declaration audit of the actual signed-class index attachment. -/

/-- info: 'JainFirst.Pairwise.TrineThomChain.signedSquare_thomClass_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineThomChain.signedSquare_thomClass_eq_sum

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialGeometricIndexData.index_eq_winding_add_corrections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialGeometricIndexData.index_eq_winding_add_corrections

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_chain_winding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_chain_winding

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_chain_additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_geometricIndexData_chain_additivity

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actual_signedIndex_additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actual_signedIndex_additivity

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineNativeThomChainClass,
    `JainFirst.Pairwise.TrineSpatialCappedPhaseClass,
    `JainFirst.Pairwise.TrineSpatialRoundPhasePrism,
    `JainFirst.Pairwise.TrineSpatialGeometricIndexData,
    `JainFirst.Pairwise.TrineSpatialGeometricChainWinding,
    `JainFirst.Pairwise.TrineHeightSignedIndexAdditivity]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Signed-index audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Signed-index audit found no declarations"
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
    logInfo m!"TRINE_SIGNED_INDEX_AXIOMS {row.compress}"
  logInfo m!"Actual signed-class index audit passed for {names.size} declarations."
