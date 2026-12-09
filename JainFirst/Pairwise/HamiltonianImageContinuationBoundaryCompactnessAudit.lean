module

import all JainFirst.Pairwise.HamiltonianImageContinuationBoundaryAffine
import all JainFirst.Pairwise.HamiltonianImageContinuationBoundaryEnergy
import all JainFirst.Pairwise.HamiltonianImageContinuationBoundaryCompactness
import all JainFirst.Pairwise.HamiltonianImageContinuationBoundaryGraph
import all JainFirst.Pairwise.HamiltonianImageContinuationBoundaryInterior
import all JainFirst.Pairwise.HamiltonianImageContinuationBoundaryReadback
import Lean

/-! Audit the actual continuation boundary half-plane extraction and readback. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.HamiltonianImageContinuationBoundaryAffine,
    `JainFirst.Pairwise.HamiltonianImageContinuationBoundaryEnergy,
    `JainFirst.Pairwise.HamiltonianImageContinuationBoundaryCompactness,
    `JainFirst.Pairwise.HamiltonianImageContinuationBoundaryGraph,
    `JainFirst.Pairwise.HamiltonianImageContinuationBoundaryInterior,
    `JainFirst.Pairwise.HamiltonianImageContinuationBoundaryReadback]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError m!"Missing continuation boundary module: {m}"
  if names.isEmpty then
    throwError "No continuation boundary declarations were audited"
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual continuation boundary axiom audit passed for {names.size} declarations."
