module

public import JainFirst.Pairwise.TrineHeightSubdiscCompactness
import all JainFirst.Pairwise.TrineHeightSubdiscCompactness
import Lean

/-! Exhaustive origin-module audit of the actual subdisc conclusions. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_compactness

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_indexOne_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_indexOne_convergence

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_isolated_finite

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_subdisc_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_subdisc_isolated_finite

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightSubdiscCompactness
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Subdisc conclusion module was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Subdisc conclusion audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing origin: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_SUBDISC_COMPACTNESS_AXIOMS {entry.compress}"
  logInfo m!"Actual subdisc compactness audit passed for {names.size} declarations."
