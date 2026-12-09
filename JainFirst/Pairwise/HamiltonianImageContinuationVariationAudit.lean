module

public import JainFirst.Pairwise.HamiltonianImageContinuationFiniteDirections
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationUniversal
import all JainFirst.Pairwise.HamiltonianImageContinuationFiniteDirections
import Lean

/-! Exhaustive audit of the actual continuation regularity and finite parameter directions. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.HamiltonianImageContinuationVariation,
    `JainFirst.Pairwise.HamiltonianImageContinuationUniversal,
    `JainFirst.Pairwise.HamiltonianImageContinuationFiniteDirections]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Continuation variation module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Continuation variation audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native continuation variation axiom audit passed for {names.size} declarations."
