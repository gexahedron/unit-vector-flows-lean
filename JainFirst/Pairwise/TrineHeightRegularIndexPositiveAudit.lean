module

import JainFirst.Pairwise.TrineKleinHilbertHeightIndexPositive
import all JainFirst.Pairwise.TrineHeightRegularIndexPositive
import all JainFirst.Pairwise.TrineKleinHilbertHeightIndexPositive
import Lean

/-! Exhaustive origin-module audit of positive actual trine indices. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_pos

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_one_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_one_components

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualPositiveIndex_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualPositiveIndex_of_regular

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairAcceptance_with_positive_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairAcceptance_with_positive_indices

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightRegularIndexPositive,
    `JainFirst.Pairwise.TrineKleinHilbertHeightIndexPositive]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Positive actual index module was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_ACTUAL_INDEX_POSITIVE_AXIOMS {entry.compress}"
  logInfo m!"Positive actual index axiom audit passed for {names.size} declarations."
