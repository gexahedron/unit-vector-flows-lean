module

import JainFirst.Pairwise.TrineHeightFamilyParityAcceptance
import all JainFirst.Pairwise.TrineHeightFamilyParityAcceptance
import Lean

/-! Exhaustive origin-module audit of the full family-uniform native parity contract. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_absoluteParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_absoluteParity

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_indexParityAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_indexParityAcceptance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightFamilyParityAcceptance
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Parity acceptance module was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson moduleName.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_FAMILY_PARITY_ACCEPTANCE_AXIOMS {entry.compress}"
  logInfo m!"Family parity acceptance axiom audit passed for {names.size} declarations."
