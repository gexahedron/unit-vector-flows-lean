module

public import JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightProjection
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightGauge
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightCoefficients
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightModel
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeight
import all JainFirst.Pairwise.TrineHeightGluingFixedWeight
import all JainFirst.Pairwise.TrineHeightGluingLocalModels
import all JainFirst.Pairwise.TrineHeightGluingInverseCoefficients
import all JainFirst.Pairwise.TrineHeightGluingInverseOperators
import all JainFirst.Pairwise.TrineHeightGluingInverse
import all JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection
import Lean

/-! Exhaustive audit of every declaration originating in the fixed-weight
physical trine directional, three local model, actual whole-splice inverse,
and selected accepted-datum weak correction modules, including private and
generated declarations. The audit allows only the standard foundational axioms. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightProjection,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightGauge,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightCoefficients,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightModel,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeight,
    `JainFirst.Pairwise.TrineHeightGluingFixedWeight,
    `JainFirst.Pairwise.TrineHeightGluingLocalModels,
    `JainFirst.Pairwise.TrineHeightGluingInverseCoefficients,
    `JainFirst.Pairwise.TrineHeightGluingInverseOperators,
    `JainFirst.Pairwise.TrineHeightGluingInverse,
    `JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trine fixed-weight audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun name ↦
        env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]! == moduleName) do
      throwError m!"Trine fixed-weight audit found no declarations in {moduleName}"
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
    logInfo m!"TRINE_HEIGHT_GLUING_SELECTED50_AXIOMS {row.compress}"
  logInfo m!"Actual fixed-weight selected weak gluing audit passed for {names.size} declarations in {modules.size} modules."
