module

public import JainFirst.Pairwise.RetractedFiniteStageCountEndpoint
public import JainFirst.Pairwise.OneDiagonalVertexCancellation
import all JainFirst.Pairwise.RawStripExactness
import all JainFirst.Pairwise.RawFiniteStageCountEndpoint
import all JainFirst.Pairwise.RawGenericFiniteEndpoint
import all JainFirst.Pairwise.RetractedEdgeComparison
import all JainFirst.Pairwise.RetractedFiniteStageCountEndpoint
import all JainFirst.Pairwise.OneDiagonalVertexCancellation
import Lean

/-! Exhaustive origin-module axiom audit of every declaration contributed
by the v2 proof reduction, including generated and private declarations.
This checks axiom dependence; it does not certify geometric construction
of the explicit native-count and counted-retract hypotheses. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.RawStripExactness,
    `JainFirst.Pairwise.RawFiniteStageCountEndpoint,
    `JainFirst.Pairwise.RawGenericFiniteEndpoint,
    `JainFirst.Pairwise.RetractedEdgeComparison,
    `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint,
    `JainFirst.Pairwise.OneDiagonalVertexCancellation]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"V2 proof reduction audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"V2 proof reduction audit found no declarations in {moduleName}"
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"V2 proof reduction audit passed for {names.size} declarations in {modules.size} owned modules."
