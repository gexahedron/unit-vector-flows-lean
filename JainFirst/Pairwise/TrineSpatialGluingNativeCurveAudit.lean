module

import all JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
import all JainFirst.Pairwise.TrineSpatialGluingNativeCurve
import all JainFirst.Pairwise.TrineSpatialGluingNativeCurveInterval
import all JainFirst.Pairwise.TrineHeightGluingNativeCurve
import Lean

/-! Exhaustive origin audit of the native local-curve construction,
including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit,
    `JainFirst.Pairwise.TrineSpatialGluingNativeCurve,
    `JainFirst.Pairwise.TrineSpatialGluingNativeCurveInterval,
    `JainFirst.Pairwise.TrineHeightGluingNativeCurve]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native curve module was not imported: {moduleName}"
    unless names.any (fun n ↦ match env.getModuleIdxFor? n with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]!.toString == moduleName.toString) do
      throwError m!"No originating declarations in {moduleName}"
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"NATIVE_CURVE53_AXIOMS {entry.compress}"
  logInfo m!"Native curve axiom audit passed for {names.size} declarations."
