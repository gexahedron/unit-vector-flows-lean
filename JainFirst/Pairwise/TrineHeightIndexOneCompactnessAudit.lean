module

public import JainFirst.Pairwise.TrineHeightChainIndex
import all JainFirst.Pairwise.TrineHeightChainIndex
public import JainFirst.Pairwise.TrineHeightIndexOneConvergence
import all JainFirst.Pairwise.TrineHeightIndexOneConvergence
public import JainFirst.Pairwise.TrineHeightIndexOneFiniteness
import all JainFirst.Pairwise.TrineHeightIndexOneFiniteness
import Lean

/-! Exhaustive audit of the explicitly conditional actual-chain index-additivity consumers. No unconditional chain-additivity theorem is supplied here. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialFiniteChainIndexAdditivity_of_absolute_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialFiniteChainIndexAdditivity_of_absolute_formula

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexOne_native_convergence_of_index_additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexOne_native_convergence_of_index_additivity

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_isolated_finite_of_index_additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_isolated_finite_of_index_additivity

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_subdisc_isolated_finite_of_index_additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_subdisc_isolated_finite_of_index_additivity

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[ `JainFirst.Pairwise.TrineHeightChainIndex, `JainFirst.Pairwise.TrineHeightIndexOneConvergence, `JainFirst.Pairwise.TrineHeightIndexOneFiniteness ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Audit did not import {moduleName}"
    let names := env.constants.fold (init := #[]) fun acc name _ ↦
      match env.getModuleIdxFor? name with
      | none => acc
      | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
    if names.isEmpty then
      throwError m!"Audit found no declarations in {moduleName}"
    for name in names do
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError m!"Unexpected axiom in {name}: {axiomName}"
    total := total + names.size
    logInfo m!"Conditional index-one compactness audit: {moduleName}: {names.size} declarations."
  logInfo m!"Conditional index-one compactness audit passed for {total} declarations in {modules.size} modules."
