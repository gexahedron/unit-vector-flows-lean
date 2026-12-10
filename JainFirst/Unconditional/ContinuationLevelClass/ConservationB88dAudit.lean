module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy
public import JainFirst.Unconditional.ContinuationLevelClass.EmbeddedBoundaryNodeContraction
public import JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscContinuousExcision
public import JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscUpperExcision
public import JainFirst.Unconditional.ContinuationLevelClass.ConfinedBubbleFreeMatchedClass
public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts
public import JainFirst.Unconditional.ContinuationLevelClass.MovingBubbleFreeClassReadout
public import JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterApproximatePatches
public import JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryDiscLeaf
public import JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafHomotopy
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafActualSurgery
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorFixedSphericalLeaf
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorActualForestSphericalLeaf
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantPaddedMass
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform
import all JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy
import all JainFirst.Unconditional.ContinuationLevelClass.EmbeddedBoundaryNodeContraction
import all JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscContinuousExcision
import all JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscUpperExcision
import all JainFirst.Unconditional.ContinuationLevelClass.ConfinedBubbleFreeMatchedClass
import all JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts
import all JainFirst.Unconditional.ContinuationLevelClass.MovingBubbleFreeClassReadout
import all JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterApproximatePatches
import all JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryDiscLeaf
import all JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafHomotopy
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafActualSurgery
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorFixedSphericalLeaf
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorActualForestSphericalLeaf
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantPaddedMass
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentCoverage
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentAtom
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentCoverage
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentAtom
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorDiscWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorDiscWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInteriorUnrepresentedWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalInteriorUnrepresentedWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill
public import JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryGraphLeafExcision
import all JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryGraphLeafExcision
public import JainFirst.Unconditional.ContinuationLevelClass.NativeInteriorGraphLeafExcision
import all JainFirst.Unconditional.ContinuationLevelClass.NativeInteriorGraphLeafExcision
import Lean

/-! Exhaustive actual-origin audit of the continuation level-class contribution.
The twenty-eight implementation modules are checked as explicit origins. Every actual-origin
declaration, including private and compiler-generated declarations, has its complete
type and recursive axioms reported. All fifty-five required public types and the
actual coefficient-lower embedding definition body are printed in full.
Only propext, Classical.choice and Quot.sound are allowed.

This checks the elaborated compact-reference homotopies, embedded-support contraction,
lower and upper local excision, compact-confinement sewing, original moving coefficient
retractions, concentration-free selected consumer, actual frozen disc- and sphere-leaf
readbacks on the noncompact target, and original-parent convergence on one strict
slow-radius diagonal after approximate child patches, and whole padded native mass
on actual moving vacant bands, locally uniform readback on occupied clean lenses,
represented descendants forced by genuine new original charts and native atoms,
and whole relative closed-ball small mass at unrepresented original attachments.
It also checks retained nearest-parent paths and occupied-exception sources, exclusion
of occupied exceptions for nearest root probes on the same ordered-band clock,
whole original interior and boundary mark control, full-domain values at actual
graph leaves, and exact disc/sphere graph-leaf class excision without an empty
stored-exception assumption. It does not certify full bubbled level-class conservation. Independent original-contract
and executable-evidence review remain required before any action status changes. -/

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy,
    `JainFirst.Unconditional.ContinuationLevelClass.EmbeddedBoundaryNodeContraction,
    `JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscContinuousExcision,
    `JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscUpperExcision,
    `JainFirst.Unconditional.ContinuationLevelClass.ConfinedBubbleFreeMatchedClass,
    `JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts,
    `JainFirst.Unconditional.ContinuationLevelClass.MovingBubbleFreeClassReadout,
    `JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterApproximatePatches,
    `JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryDiscLeaf,
    `JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal,
    `JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafHomotopy,
    `JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafActualSurgery,
    `JainFirst.Unconditional.ContinuationLevelClass.InteriorFixedSphericalLeaf,
    `JainFirst.Unconditional.ContinuationLevelClass.InteriorActualForestSphericalLeaf,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantPaddedMass,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentCoverage,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentAtom,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorDiscWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalInteriorUnrepresentedWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill,
    `JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryGraphLeafExcision,
    `JainFirst.Unconditional.ContinuationLevelClass.NativeInteriorGraphLeafExcision]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Floer.SquareNeighborhoodRetracts.exists_pos_fixed_end_homotopy_near_compact, `JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.signed_square_lower_rect_seam_controlled, `JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscContinuousExcision, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.signed_square_lower_disc_class_excision, `JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscContinuousExcision, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compactified_range_subset_of_closed_of_physical, `JainFirst.Unconditional.ContinuationLevelClass.ConfinedBubbleFreeMatchedClass, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.matchedConfined_eventually_coefficientClass_of_no_punctures, `JainFirst.Unconditional.ContinuationLevelClass.ConfinedBubbleFreeMatchedClass, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.coefficientLowerEmbedding, `JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts, "definition"),
    (`JainFirst.Unconditional.ContinuationLevelClass.coefficientLowerEmbedding_apply, `JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.coefficientLowerEmbedding_range, `JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.coefficientLowerEmbedding_range_eq_movingCoefficientLower, `JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_movingCoefficientSquareNeighborhoodRetracts, `JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.nonempty_movingCoefficientSquareNeighborhoodRetracts, `JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_eventually_coefficientClass_of_no_punctures, `JainFirst.Unconditional.ContinuationLevelClass.MovingBubbleFreeClassReadout, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.signed_square_upper_disc_class_excision, `JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscUpperExcision, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_regular_reads_preserved_by_vanishing_child_changes, `JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterApproximatePatches, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.original_packed_parent_approximate_values_away_from_attachments, `JainFirst.Unconditional.ContinuationLevelClass.ActualParentReadbackAfterApproximatePatches, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_embeddedBoundary_node_contraction, `JainFirst.Unconditional.ContinuationLevelClass.EmbeddedBoundaryNodeContraction, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_lower_disc_leaf_excision, `JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryDiscLeaf, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_upper_disc_leaf_excision, `JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryDiscLeaf, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_strict_refinement_vanishing_weighted_scales, `JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.original_forest_exists_strict_cut_diagonal, `JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.original_parent_patched_values_on_strict_cut_diagonal, `JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_uniform_ambient_homotopy_near_compact, `JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.native_leaf_cap_homotopic_from_original_core, `JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.signed_square_native_single_sphere_leaf_excision, `JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafActualSurgery, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.native_fixed_continuation_exact_controlled_spherical_leaf_class_excision, `JainFirst.Unconditional.ContinuationLevelClass.InteriorFixedSphericalLeaf, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_sphere_leaf_excision, `JainFirst.Unconditional.ContinuationLevelClass.InteriorActualForestSphericalLeaf, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_vacant_padded_half_annuli_small_mass, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantPaddedMass, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantPaddedMass, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_occupied_boundary_lens_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_ghosts_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.exists_old_descendant_at_original_attachment, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentCoverage, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_old_descendant_of_original_parent_atom, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentAtom, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.eventually_small_ball_integral_of_no_subsequence_atom, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.eventually_small_relative_closed_ball_integral_of_no_subsequence_atom, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNoAtomSmallMass, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_matched_native_forest_with_nearest_rows, `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_direct_child_path_at_represented_puncture, `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_with_nearest_rows_of_anchored_native_marks, `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_original_rescalings_with_nearest_rows_of_actual_neck_marks, `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_extraction_with_nearest_rows, `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_interior_common_finite_old_fences_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_native_fences_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.nearest_original_probe_excludes_intrusive_lens_point, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.nearest_root_probe_avoids_occupied_exceptions, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNearestProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_interior_disc_oscillation, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorDiscWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_interior_whole_mark_of_no_old_descendant, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInteriorUnrepresentedWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_whole_neighborhood_of_no_old_descendant, `JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_values_away_from_represented_sites, `JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_boundary_graph_leaf_values_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_plane_values_away_from_represented_sites, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozen_actual_plane_graph_leaf_values_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_actual_lower_graph_leaf_excision, `JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryGraphLeafExcision, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_actual_upper_graph_leaf_excision, `JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryGraphLeafExcision, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_sphere_graph_leaf_excision, `JainFirst.Unconditional.ContinuationLevelClass.NativeInteriorGraphLeafExcision, "theorem")]
  unless owners.size == 28 && required.size == 55 do
    throwError "Continuation level-class implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationLevelClass.coefficientLowerEmbedding]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation level-class contract definition absent from inventory: {contractName}"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate continuation-level-class implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-level-class implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-level-class owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-level-class owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-level-class owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationLevelClass." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-level-class source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-level-class required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-level-class head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-level-class public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-level-class public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-level-class head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-level-class head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-level-class head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-level-class head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-level-class head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete continuation-level-class public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_LEVEL_CLASS_B88D_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation level-class contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation level-class contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation level-class contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_LEVEL_CLASS_B88D_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Continuation-level-class actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-level-class actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-level-class axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Actual-origin declaration has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete actual-origin declaration type rendering: {name}"
      let row := Json.mkObj [
        ("type", toJson renderedType),
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_LEVEL_CLASS_B88D_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_LEVEL_CLASS_B88D_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_LEVEL_CLASS_B88D_TOTAL {summary.compress}"
