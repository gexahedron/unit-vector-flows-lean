module

public import JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle
import all JainFirst.Pairwise.TrineSpatialPrescribedEndFactors
import all JainFirst.Pairwise.TrineSpatialCoherentCappedPhase
import all JainFirst.Pairwise.TrineSpatialChordEndNormalization
import all JainFirst.Pairwise.TrineHeightCoherentIndexPhase
import all JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle
import Lean

/-! Exhaustive origin-module audit of the actual coherent endpoint integer. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_prescribedEnd_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_prescribedEnd_factors

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineCoherentBoundaryPhaseIndexRealization_of_prescribedEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineCoherentBoundaryPhaseIndexRealization_of_prescribedEnds

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.endReadout_eq_of_prescribedHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.endReadout_eq_of_prescribedHeight

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineChordEndNormalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineChordEndNormalization

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_coherentPhase_of_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_coherentPhase_of_normalization

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_coherentPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_coherentPhase

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.fredholm_coherentBoundaryAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.fredholm_coherentBoundaryAngle

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_boundaryAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_boundaryAngle

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialPrescribedEndFactors,
    `JainFirst.Pairwise.TrineSpatialCoherentCappedPhase,
    `JainFirst.Pairwise.TrineSpatialChordEndNormalization,
    `JainFirst.Pairwise.TrineHeightCoherentIndexPhase,
    `JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Coherent endpoint module was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Coherent endpoint audit found no declarations"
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
    logInfo m!"TRINE_COHERENT_ENDPOINT_AXIOMS {entry.compress}"
  logInfo m!"Actual coherent endpoint integer audit passed for {names.size} declarations."
