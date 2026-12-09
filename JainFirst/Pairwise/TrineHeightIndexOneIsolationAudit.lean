module

public import JainFirst.Pairwise.TrineHeightIndexOneIsolation
import all JainFirst.Pairwise.TrineHeightIndexOneIsolation
import Lean

/-! Audit the actual index-one isolation converse, including private
inherited slice structures and every generated declaration. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineStripChart_isolated_of_index_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineStripChart_isolated_of_index_one

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineStripChart_isolated_at_zero_of_index_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineStripChart_isolated_at_zero_of_index_one

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_of_actualIndex_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_of_actualIndex_one

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightIndexOneIsolation
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Trine index-one isolation audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Trine index-one isolation audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Trine index-one isolation audit passed for {names.size} declarations."
