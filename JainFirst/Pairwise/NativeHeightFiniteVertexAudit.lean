module

public import JainFirst.Pairwise.NativeHeightFiniteVertex
public import JainFirst.Pairwise.TrineKleinHilbertHeightFiniteVertex
import all JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Pairwise.TrineKleinHilbertHeightFiniteVertex
import Lean

/-! Axiom audit for the actual four-chord finite-count cancellation. -/

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_support

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_eq_zero

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightFinite_count_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightFinite_count_eq_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData_with_finite_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_regularData_with_finite_vertex

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.NativeHeightFiniteVertex,
    `JainFirst.Pairwise.TrineKleinHilbertHeightFiniteVertex]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native finite vertex audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"Native finite vertex audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native finite vertex audit passed for {names.size} declarations."
