module

public import JainFirst.Pairwise.HamiltonianImageNativeCounts
import all JainFirst.Pairwise.HamiltonianImageNativeCounts
import Lean

/-!
# Exhaustive axiom audit of the actual Hamiltonian-image count comparison

Every declaration emitted by the native comparison module, including generated
helpers, is checked against Lean's three standard logical axioms.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.HamiltonianImageNativeCounts
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Native Hamiltonian-image count module was not imported"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Native Hamiltonian-image count audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Hamiltonian-image native count axiom audit passed for {names.size} declarations."
