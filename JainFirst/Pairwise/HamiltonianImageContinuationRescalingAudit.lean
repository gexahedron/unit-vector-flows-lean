module

public import JainFirst.Pairwise.HamiltonianImageContinuationRescaling
import all JainFirst.Pairwise.HamiltonianImageContinuationRescaling
import Lean

/-! Audit the actual continuation equation's affine rescaling and freezing. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mod := `JainFirst.Pairwise.HamiltonianImageContinuationRescaling
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == mod then acc.push name else acc
  if names.isEmpty then
    throwError m!"Continuation rescaling audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Continuation affine rescaling axiom audit passed for {names.size} declarations."
