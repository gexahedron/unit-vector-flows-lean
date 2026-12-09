module

public import JainFirst.Pairwise.TrineHeightIndexTwoOffDiagonalCompactness
import all JainFirst.Pairwise.TrineHeightIndexTwoOffDiagonalCompactness
import Lean

/-! Exhaustive declaration audit of original off-diagonal index-two compactness. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_offDiagonal_compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_offDiagonal_compactness

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`JainFirst.Pairwise.TrineHeightIndexTwoOffDiagonalCompactness]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Off-diagonal index-two audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Off-diagonal index-two audit found no declarations"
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
    logInfo m!"TRINE_OFFDIAGONAL_INDEXTWO48_AXIOMS {row.compress}"
  logInfo m!"Actual off-diagonal index-two audit passed for {names.size} declarations."
