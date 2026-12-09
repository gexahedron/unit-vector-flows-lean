module

public import JainFirst.Pairwise.HamiltonianImageContinuationChartC1
import all JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness
import all JainFirst.Pairwise.HamiltonianImageContinuationChartC1
import Lean

/-! Audit the original continuation equation's interior compactness and derivative convergence. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness,
    `JainFirst.Pairwise.HamiltonianImageContinuationChartC1]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Continuation chart module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Continuation chart audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Continuation chart compactness axiom audit passed for {names.size} declarations."
