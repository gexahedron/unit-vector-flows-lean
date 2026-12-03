module

public import JainFirst.Pairwise.TrineSpatialGluingNeckControl
import all JainFirst.Pairwise.TrineSpatialGluingNeckControl
import Lean

/-! Exhaustive audit of the actual central-neck confinement proof,
including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineSpatialGluingNeckControl
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Trine neck-control audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Trine neck-control audit found no declarations in {moduleName}"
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
    logInfo m!"TRINE_SPATIAL_GLUING_NECK_CONTROL51_AXIOMS {row.compress}"
  logInfo m!"Actual physical neck-control audit passed for {names.size} declarations."
