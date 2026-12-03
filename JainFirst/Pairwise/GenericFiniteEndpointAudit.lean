module

public import JainFirst.Pairwise.GenericFiniteEndpoint
public import JainFirst.Pairwise.GraphNativeFiniteCount
public import JainFirst.Pairwise.NativeHeightFiniteSymmetry
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GenericFiniteEndpoint
import all JainFirst.Pairwise.GraphNativeFiniteCount
import all JainFirst.Pairwise.NativeHeightFiniteSymmetry
import Lean

/-! Exhaustive origin-module audit of the finite generic endpoint, the
native base transfer and the actual finite symmetry counts. -/

/-- info: 'JainFirst.Pairwise.jainFirstConjecture_of_genericFiniteCountWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.jainFirstConjecture_of_genericFiniteCountWitnesses

/-- info: 'JainFirst.Pairwise.GraphCoefficients.nativeBaseCounts_matrixOver_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.nativeBaseCounts_matrixOver_zero

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_finite_count_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_finite_count_eq_zero

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightSwap_finite_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightSwap_finite_count

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.FiniteStageCountEndpoint,
    `JainFirst.Pairwise.GenericFiniteEndpoint,
    `JainFirst.Pairwise.GraphNativeFiniteCount,
    `JainFirst.Pairwise.NativeHeightFiniteSymmetry]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Finite count audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"Finite count audit found no declarations in {moduleName}"
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Finite native count and generic endpoint audit passed for {names.size} declarations."
