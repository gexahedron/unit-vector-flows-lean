module

import JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm
import all JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
import all JainFirst.Pairwise.TrineSpatialHeightFamilyIndex
import all JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm
import Lean

/-! Standard-axiom audit of the actual first-height family interval. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialIndexNormalizedLimitPlanes_eq_of_commonEndReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialIndexNormalizedLimitPlanes_eq_of_commonEndReadout

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.limitPlanes_eq_of_prescribedHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.limitPlanes_eq_of_prescribedHeight

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_heightFamily_uniformEndGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_heightFamily_uniformEndGap

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_fredholmCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_fredholmCenter

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialHeightFamilyWeight,
    `JainFirst.Pairwise.TrineSpatialHeightFamilyIndex,
    `JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Family Fredholm module was not imported: {moduleName}"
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
    logInfo m!"FAMILYFREDHOLM_AXIOMS {entry.compress}"
  logInfo m!"Family Fredholm axiom audit passed for {names.size} declarations."
