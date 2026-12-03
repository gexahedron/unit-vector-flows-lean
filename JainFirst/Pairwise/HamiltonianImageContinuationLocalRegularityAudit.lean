module

public import JainFirst.Pairwise.HamiltonianImageContinuationLocalCounts
import all JainFirst.Pairwise.HamiltonianImageContinuationLocalRegularity
import all JainFirst.Pairwise.HamiltonianImageContinuationLocalCounts
import Lean

/-! Audit local regularity and rigidity for the actual finite Hamiltonian directions. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.HamiltonianImageContinuationLocalRegularity,
    `JainFirst.Pairwise.HamiltonianImageContinuationLocalCounts]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Continuation local regularity audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Continuation local regularity axiom audit passed for {names.size} declarations."
