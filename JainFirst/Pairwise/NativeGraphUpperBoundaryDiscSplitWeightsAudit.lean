module

public import JainFirst.Pairwise.NativeGraphUpperBoundaryDiscSplitWeights
import all JainFirst.Floer.StripHalfTurn
import all JainFirst.Floer.SignedSquareHalfTurn
import all JainFirst.Floer.NativeStripUpperBoundaryScaleGlobalDiscClass
import all JainFirst.Floer.NativePhysicalUpperDiscClassWitness
import all JainFirst.Pairwise.NativeGraphUpperBoundaryDiscSplitWeights
import Lean

/-! Axiom and declaration audit for the actual selected upper-disc split. -/

#check @JainFirst.Floer.Strip.halfTurn
#print axioms JainFirst.Floer.Strip.halfTurn
#check @JainFirst.Floer.signedSquareClass_halfTurn_difference
#print axioms JainFirst.Floer.signedSquareClass_halfTurn_difference
#check @JainFirst.Floer.V4.exists_eventually_actualStrip_upperDisc_class_difference
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_upperDisc_class_difference
#check @JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_eventually_upperDisc_classDifference
#print axioms JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_eventually_upperDisc_classDifference
#check @JainFirst.Pairwise.GraphCoefficients.actualStage_firstUpperDisc_unitMonomial_split
#print axioms JainFirst.Pairwise.GraphCoefficients.actualStage_firstUpperDisc_unitMonomial_split

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.StripHalfTurn,
    `JainFirst.Floer.SignedSquareHalfTurn,
    `JainFirst.Floer.NativeStripUpperBoundaryScaleGlobalDiscClass,
    `JainFirst.Floer.NativePhysicalUpperDiscClassWitness,
    `JainFirst.Pairwise.NativeGraphUpperBoundaryDiscSplitWeights]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Upper-disc module missing from audit: {moduleName}"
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
    logInfo m!"UPPER_DISC_AXIOMS {entry.compress}"
  logInfo m!"Upper-disc axiom audit passed for {names.size} declarations."
