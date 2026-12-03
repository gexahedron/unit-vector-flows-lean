module

public import JainFirst.Pairwise.HamiltonianImageContinuationRoundTrip
public import JainFirst.Pairwise.HamiltonianImageContinuationWeights
import all JainFirst.Pairwise.HamiltonianImageContinuationData
import all JainFirst.Pairwise.HamiltonianImageContinuationCurvature
import all JainFirst.Pairwise.HamiltonianImageContinuationRoundTrip
import all JainFirst.Pairwise.HamiltonianImageContinuationWeights
import Lean

/-! Exhaustive audit of the native independent-data continuation constructions. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.HamiltonianImageContinuationData,
    `JainFirst.Pairwise.HamiltonianImageContinuationCurvature,
    `JainFirst.Pairwise.HamiltonianImageContinuationRoundTrip,
    `JainFirst.Pairwise.HamiltonianImageContinuationWeights]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native continuation module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Native continuation audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Hamiltonian-image native continuation axiom audit passed for {names.size} declarations."
