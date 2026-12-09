module

public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import all JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import Lean

/-! Audit the original continuation equation's ordinary window readout at either end. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mod := `JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == mod then acc.push name else acc
  if names.isEmpty then
    throwError m!"Continuation escaping-end audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Continuation escaping-end axiom audit passed for {names.size} declarations."
