module

import all JainFirst.Floer.BoundaryScaleDiscCap
import all JainFirst.Floer.BoundaryScaleCayleyReadback
import all JainFirst.Floer.BoundaryScaleTargetContraction
import all JainFirst.Floer.BoundaryScaleContinuousDiscClass
import all JainFirst.Floer.BoundaryScaleLens
import all JainFirst.Floer.BoundaryScalePatchFilling
import all JainFirst.Floer.NativeStripBoundaryScaleDiscClass
import all JainFirst.Floer.NativePhysicalDiscCapWitness
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
import Lean

/-- info: 'JainFirst.Floer.boundaryScaleDeformation_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleDeformation_boundary

/-- info: 'JainFirst.Floer.boundaryScaleDeformation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleDeformation_zero

/-- info: 'JainFirst.Floer.boundaryScaleDeformation_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleDeformation_inside

/-- info: 'JainFirst.Floer.boundaryScaleDeformation_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleDeformation_outside

/-- info: 'JainFirst.Floer.Disc.boundaryScaleCap_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Disc.boundaryScaleCap_class

/-- info: 'JainFirst.Floer.boundaryScaleCayley_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleCayley_radius

/-- info: 'JainFirst.Floer.Disc.boundaryScaleCap_read_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Disc.boundaryScaleCap_read_inside

/-- info: 'JainFirst.Floer.Disc.boundaryScaleCap_read_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Disc.boundaryScaleCap_read_outside

/-- info: 'JainFirst.Floer.boundaryScaleLensRead_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleLensRead_norm_le

/-- info: 'JainFirst.Floer.boundaryScaleLensRead_cayley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleLensRead_cayley

/-- info: 'JainFirst.Floer.boundaryScaleLensRead_cayley_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleLensRead_cayley_inv

/-- info: 'JainFirst.Floer.boundaryScaleLensRead_im_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleLensRead_im_zero

/-- info: 'JainFirst.Floer.Disc.toLabelledContinuousDisc_relClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Disc.toLabelledContinuousDisc_relClass

/-- info: 'JainFirst.Floer.LabelledContinuousDisc.exists_pos_relClass_eq_of_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.LabelledContinuousDisc.exists_pos_relClass_eq_of_dist_lt

/-- info: 'JainFirst.Floer.exists_labelledBoundaryScaleFill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_labelledBoundaryScaleFill

/-- info: 'JainFirst.Floer.V4.exists_lagrangianBoundary_node_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_lagrangianBoundary_node_contraction

/-- info: 'JainFirst.Floer.V4.exists_eventually_actualStrip_boundaryScale_discClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_boundaryScale_discClass

/-- info: 'JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_eventually_boundaryScale_discClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_eventually_boundaryScale_discClass

/-- info: 'JainFirst.Pairwise.GraphCoefficients.actualStage_firstBoundaryDiscCap_unitMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.actualStage_firstBoundaryDiscCap_unitMonomial

open Lean Elab Command

/-! Check private helpers and generated declarations as well as the public guards. -/
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.BoundaryScaleDiscCap,
    `JainFirst.Floer.BoundaryScaleCayleyReadback,
    `JainFirst.Floer.BoundaryScaleTargetContraction,
    `JainFirst.Floer.BoundaryScaleContinuousDiscClass,
    `JainFirst.Floer.BoundaryScaleLens,
    `JainFirst.Floer.BoundaryScalePatchFilling,
    `JainFirst.Floer.NativeStripBoundaryScaleDiscClass,
    `JainFirst.Floer.NativePhysicalDiscCapWitness,
    `JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Boundary-scale cap module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Boundary-scale cap audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Boundary-scale physical disc cap axiom audit passed for {names.size} declarations."
