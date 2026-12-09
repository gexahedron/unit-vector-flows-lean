module

public import JainFirst.Pairwise.HamiltonianImageContinuationClassArea
import all JainFirst.Pairwise.HamiltonianImageContinuationClassArea
import Lean

/-! Audit the actual continuation strip's full-width class-area comparison. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mod := `JainFirst.Pairwise.HamiltonianImageContinuationClassArea
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == mod then acc.push name else acc
  if names.isEmpty then
    throwError m!"Continuation labelled class-area audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Continuation labelled class-area axiom audit passed for {names.size} declarations."
