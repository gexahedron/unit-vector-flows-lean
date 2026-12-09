module

public import JainFirst.Pairwise.TrineHeightGluingIsolatedPair
public import JainFirst.Pairwise.TrineHeightGluingPreglue
import all JainFirst.Pairwise.TrineSpatialGluingInverse
import all JainFirst.Pairwise.TrineHeightGluingComponents
import all JainFirst.Pairwise.TrineHeightGluingTails
import all JainFirst.Pairwise.TrineHeightGluingPreglue
import all JainFirst.Pairwise.TrineSpatialGluingCoefficients
import all JainFirst.Pairwise.TrineSpatialGluingDirectional
import all JainFirst.Pairwise.TrineHeightGluingIsolated
import all JainFirst.Pairwise.TrineSpatialGluingReadout
import all JainFirst.Pairwise.TrineSpatialGluingReadoutEnds
import all JainFirst.Pairwise.TrineSpatialGluingFibreRadius
import all JainFirst.Pairwise.TrineHeightGluingMiddle
import all JainFirst.Pairwise.TrineHeightGluingCompactNeck
import all JainFirst.Pairwise.TrineSpatialGluingTrace
import all JainFirst.Pairwise.TrineHeightGluingSpliceTube
import all JainFirst.Pairwise.TrineHeightGluingIsolatedPair
import Lean

/-! Exhaustive audit of every declaration originating in the original
physical trine gluing producer modules, including private and generated
declarations. The audit allows only the standard foundational axioms. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingInverse,
    `JainFirst.Pairwise.TrineHeightGluingComponents,
    `JainFirst.Pairwise.TrineHeightGluingTails,
    `JainFirst.Pairwise.TrineHeightGluingPreglue,
    `JainFirst.Pairwise.TrineSpatialGluingCoefficients,
    `JainFirst.Pairwise.TrineSpatialGluingDirectional,
    `JainFirst.Pairwise.TrineHeightGluingIsolated,
    `JainFirst.Pairwise.TrineSpatialGluingReadout,
    `JainFirst.Pairwise.TrineSpatialGluingReadoutEnds,
    `JainFirst.Pairwise.TrineSpatialGluingFibreRadius,
    `JainFirst.Pairwise.TrineHeightGluingMiddle,
    `JainFirst.Pairwise.TrineHeightGluingCompactNeck,
    `JainFirst.Pairwise.TrineSpatialGluingTrace,
    `JainFirst.Pairwise.TrineHeightGluingSpliceTube,
    `JainFirst.Pairwise.TrineHeightGluingIsolatedPair]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trine gluing audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun name ↦
        env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]! == moduleName) do
      throwError m!"Trine gluing audit found no declarations in {moduleName}"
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
    logInfo m!"TRINE_HEIGHT_GLUING49_AXIOMS {row.compress}"
  logInfo m!"Original physical trine gluing audit passed for {names.size} declarations in {modules.size} modules."
