module

public import JainFirst.Pairwise.NativeGraphBoundaryDiscSplitWeights
public import JainFirst.Floer.NativeStripBoundaryScaleGlobalRectangle

import all JainFirst.Floer.BoundaryScaleRectangleClassReads
import all JainFirst.Floer.BoundaryScaleCompactPrismRead
import all JainFirst.Floer.BoundaryScaleLowerPatchClassExcision
import all JainFirst.Floer.NativeStripBoundaryScaleGlobalRectangle
import all JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy
import all JainFirst.Floer.BoundaryScaleProtectedSeam
import all JainFirst.Floer.BoundaryScaleExteriorPreserved
import all JainFirst.Floer.BoundaryScaleRectangleAffineRead
import all JainFirst.Floer.NativeStripBoundaryScaleControlledRectangle
import all JainFirst.Floer.BoundaryScaleRectanglePhysicalClock
import all JainFirst.Floer.BoundaryScaleRectangleDiscRead
import all JainFirst.Floer.BoundaryScaleRectangleOrientedCap
import all JainFirst.Floer.NativeStripBoundaryScaleGlobalDiscClass
import all JainFirst.Floer.NativePhysicalLowerDiscClassWitness
import all JainFirst.Pairwise.NativeGraphBoundaryDiscSplitWeights
import Lean

/-!
# Axiom audit for exact global lower bubble assignment

This follows the actual first-bubble witness into the original-minus-
complement integral class and the graph Laurent factor. It does not
assert an identification of the complementary map with a limit strip.
-/

/-- info: 'JainFirst.Floer.signedSquareClass_diff_eq_lowerPatchRectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.signedSquareClass_diff_eq_lowerPatchRectangle

/-- info: 'JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDiscRectangle_class_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDiscRectangle_class_difference

/-- info: 'JainFirst.Floer.exists_signedSquare_lower_compactSeam_controlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_signedSquare_lower_compactSeam_controlled

/-- info: 'JainFirst.Floer.boundaryScaleDeformation_maps_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryScaleDeformation_maps_exterior

/-- info: 'JainFirst.Floer.V4.exists_eventually_actualStrip_lowerRectSeam_controlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_lowerRectSeam_controlled

/-- info: 'JainFirst.Floer.boundaryRectangleTerminal_artificial_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryRectangleTerminal_artificial_sides

/-- info: 'JainFirst.Floer.boundaryRectangleTerminal_bottom_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.boundaryRectangleTerminal_bottom_homotopy

/-- info: 'JainFirst.Floer.signedSquareClass_of_oriented_disc_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.signedSquareClass_of_oriented_disc_rectangle

/-- info: 'JainFirst.Floer.Disc.boundaryRectangleCap_signedClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Disc.boundaryRectangleCap_signedClass

/-- info: 'JainFirst.StripPrism.patchRectangleClass_eq_signedAffineRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripPrism.patchRectangleClass_eq_signedAffineRead

/-- info: 'JainFirst.Floer.V4.patchRectangleClass_eq_lowerPhysicalRectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.patchRectangleClass_eq_lowerPhysicalRectangle

/-- info: 'JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDisc_class_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDisc_class_difference

/-- info: 'JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_eventually_lowerDisc_classDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_eventually_lowerDisc_classDifference

/-- info: 'JainFirst.Pairwise.GraphCoefficients.actualStage_firstLowerDisc_unitMonomial_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.actualStage_firstLowerDisc_unitMonomial_split

open Lean Elab Command

/-! Check private helpers and generated declarations as well as the public guards. -/
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.BoundaryScaleRectangleClassReads,
    `JainFirst.Floer.BoundaryScaleCompactPrismRead,
    `JainFirst.Floer.BoundaryScaleLowerPatchClassExcision,
    `JainFirst.Floer.NativeStripBoundaryScaleGlobalRectangle,
    `JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy,
    `JainFirst.Floer.BoundaryScaleProtectedSeam,
    `JainFirst.Floer.BoundaryScaleExteriorPreserved,
    `JainFirst.Floer.BoundaryScaleRectangleAffineRead,
    `JainFirst.Floer.NativeStripBoundaryScaleControlledRectangle,
    `JainFirst.Floer.BoundaryScaleRectanglePhysicalClock,
    `JainFirst.Floer.BoundaryScaleRectangleDiscRead,
    `JainFirst.Floer.BoundaryScaleRectangleOrientedCap,
    `JainFirst.Floer.NativeStripBoundaryScaleGlobalDiscClass,
    `JainFirst.Floer.NativePhysicalLowerDiscClassWitness,
    `JainFirst.Pairwise.NativeGraphBoundaryDiscSplitWeights]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Actual lower-disc global class module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Actual lower-disc global class audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual lower-disc global class axiom audit passed for {names.size} declarations."
