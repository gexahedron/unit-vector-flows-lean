module

public import JainFirst.Pairwise.HamiltonianImageContinuationFiniteFamily
public import JainFirst.Pairwise.HamiltonianImageContinuationConcentration
import all JainFirst.Pairwise.HamiltonianImageContinuationFiniteFamily
import all JainFirst.Pairwise.HamiltonianImageContinuationConcentration
import Lean

/-! Audit the actual finite Hamiltonian families and concentration-center construction. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.HamiltonianImageContinuationFiniteFamily,
    `JainFirst.Pairwise.HamiltonianImageContinuationConcentration]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Continuation finite-family module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Continuation finite-family audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Continuation finite-family and concentration axiom audit passed for {names.size} declarations."
