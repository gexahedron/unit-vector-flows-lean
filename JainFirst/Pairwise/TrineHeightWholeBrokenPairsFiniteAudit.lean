module

public import JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite
import all JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite
import Lean

/-! Exhaustive origin audit of unrestricted finiteness of the original
two-level isolated-pair carriers with global and native boundary labels. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_brokenPairs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_brokenPairs_finite

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_brokenPairs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_brokenPairs_finite

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Whole broken-pair audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Whole broken-pair audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_WHOLE_BROKEN_PAIRS48_AXIOMS {row.compress}"
  logInfo m!"Original whole broken-pair audit passed for {names.size} declarations."
