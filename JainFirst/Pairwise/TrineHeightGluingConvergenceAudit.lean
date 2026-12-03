module

public import JainFirst.Pairwise.TrineHeightGluingConvergence
import all JainFirst.Pairwise.TrineSpatialGluingConvergence
import all JainFirst.Pairwise.TrineHeightGluingConvergence
import Lean

/-! Exhaustive audit of all public, private, and generated declarations
in the physical convergence modules. Only the standard foundational
axioms are permitted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingConvergence,
    `JainFirst.Pairwise.TrineHeightGluingConvergence]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trine convergence audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun name ↦
        env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]! == moduleName) do
      throwError m!"Trine convergence audit found no declarations in {moduleName}"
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
    logInfo m!"TRINE_HEIGHT_GLUING_CONVERGENCE51_AXIOMS {row.compress}"
  logInfo m!"Actual physical convergence audit passed for {names.size} declarations in {modules.size} modules."
