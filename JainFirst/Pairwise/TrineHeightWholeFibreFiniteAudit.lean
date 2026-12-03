module

public import JainFirst.Pairwise.TrineHeightWholeFibreFinite
import all JainFirst.Pairwise.TrineHeightIndexOneConcentration
import all JainFirst.Pairwise.TrineHeightIndexOneCompactness
import all JainFirst.Pairwise.TrineHeightWholeFibreFinite
import Lean

/-! Exhaustive origin audit of concentration exclusion, unrestricted
original index-one compactness and whole isolated-fibre finiteness. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexOne_single_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexOne_single_selected

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexOne_native_compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexOne_native_compactness

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_finite

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_isolated_finite

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightIndexOneConcentration,
    `JainFirst.Pairwise.TrineHeightIndexOneCompactness,
    `JainFirst.Pairwise.TrineHeightWholeFibreFinite]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Whole isolated-fibre audit did not import {moduleName}"
    unless names.any (fun name ↦
        (env.getModuleIdxFor? name).any (fun idx ↦ env.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"Whole isolated-fibre audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let moduleName := env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_WHOLE_FIBRE48_AXIOMS {row.compress}"
  logInfo m!"Original whole isolated-fibre audit passed for {names.size} declarations."
