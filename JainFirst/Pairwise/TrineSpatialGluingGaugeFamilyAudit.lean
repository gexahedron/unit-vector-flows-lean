module

import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource
import all JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields
import all JainFirst.Pairwise.TrineSpatialGluingGaugeJetInverse
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles
import all JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActual
import Lean

/-! Exhaustive origin audit of the chosen continuous source gauge family. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeJetInverse,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActual]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Gauge family 53 module was not imported: {moduleName}"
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
    logInfo m!"GAUGE_FAMILY53_AXIOMS {entry.compress}"
  logInfo m!"Gauge family 53 axiom audit passed for {names.size} declarations."
