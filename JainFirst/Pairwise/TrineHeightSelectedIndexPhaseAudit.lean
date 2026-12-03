module

import JainFirst.Pairwise.TrineHeightSelectedIndexPhase
import all JainFirst.Pairwise.TrineSpatialCappedPhase
import all JainFirst.Pairwise.TrineSpatialCappedPhaseIndex
import all JainFirst.Pairwise.TrineHeightSelectedIndexPhase
import Lean

/-! Exhaustive origin-module audit of the actual trine capped-phase integer. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineBoundaryPhaseIndexRealization_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineBoundaryPhaseIndexRealization_of_plateau

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.fredholm_cappedPhaseIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.fredholm_cappedPhaseIndex

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.actualSection_cappedPhaseIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.actualSection_cappedPhaseIndex

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_cappedPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualIndex_cappedPhase

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_cappedPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_cappedPhase

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialCappedPhase,
    `JainFirst.Pairwise.TrineSpatialCappedPhaseIndex,
    `JainFirst.Pairwise.TrineHeightSelectedIndexPhase]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Actual capped-phase module was not imported: {moduleName}"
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
    logInfo m!"TRINE_CAPPED_PHASE_AXIOMS {entry.compress}"
  logInfo m!"Actual capped-phase axiom audit passed for {names.size} declarations."
