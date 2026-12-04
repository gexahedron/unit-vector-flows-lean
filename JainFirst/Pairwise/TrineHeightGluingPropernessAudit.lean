module

public import JainFirst.Pairwise.TrineHeightGluingPropernessFinite
import all JainFirst.Pairwise.TrineSpatialGluingProperness
import all JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient
import all JainFirst.Pairwise.TrineHeightGluingSeparation
import all JainFirst.Pairwise.TrineHeightGluingProperness
import all JainFirst.Pairwise.TrineHeightGluingPropernessFinite
import Lean

/-! Exhaustive actual-origin audit, including private and generated declarations, of the two-level separation and native quotient compact-escape proofs. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingProperness,
    `JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient,
    `JainFirst.Pairwise.TrineHeightGluingSeparation,
    `JainFirst.Pairwise.TrineHeightGluingProperness,
    `JainFirst.Pairwise.TrineHeightGluingPropernessFinite]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Gluing properness audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun name ↦
        env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]! == moduleName) do
      throwError m!"Gluing properness audit found no declarations in {moduleName}"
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
    logInfo m!"TRINE_GLUING_PROPERNESS52_AXIOMS {row.compress}"
  logInfo m!"Actual native quotient escape audit passed for {names.size} declarations in {modules.size} modules."
