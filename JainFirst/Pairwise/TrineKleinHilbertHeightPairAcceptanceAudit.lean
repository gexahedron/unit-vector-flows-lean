module

import JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance
import all JainFirst.Pairwise.TrineHeightFamilyParityAcceptance
import all JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance
import all JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance
import Lean

/-! Exhaustive origin-module audit of the selected native acceptance attachment. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_realizedStripChart_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_realizedStripChart_of_regular

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_pairAcceptance

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairRegularityAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairRegularityAcceptance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightFamilyParityAcceptance,
    `JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance,
    `JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native acceptance module was not imported: {moduleName}"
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
    logInfo m!"TRINE_PAIR_ACCEPTANCE_AXIOMS {entry.compress}"
  logInfo m!"Native pair acceptance axiom audit passed for {names.size} declarations."
