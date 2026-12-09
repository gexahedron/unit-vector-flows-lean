module

public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjection
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated
import Lean

/-! Exhaustive actual-origin audit, including private and generated declarations, of the actual compact trace projections and their translated first jets. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjection,
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated,
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets,
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trace projection audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun name ↦
        env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]! == moduleName) do
      throwError m!"Trace projection audit found no declarations in {moduleName}"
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
    logInfo m!"TRINE_TRACE_PROJECTION52_AXIOMS {row.compress}"
  logInfo m!"Actual trace projection audit passed for {names.size} declarations in {modules.size} modules."
