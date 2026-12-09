module

public import JainFirst.Unconditional.ContinuationBreakingIndex.Slice
public import JainFirst.Unconditional.ContinuationBreakingIndex.Estimate
public import JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation
public import JainFirst.Unconditional.ContinuationBreakingIndex.Uniform
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficients
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
public import JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJetsBound
public import JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJets
public import JainFirst.Unconditional.ContinuationBreakingIndex.Framed
public import JainFirst.Unconditional.ContinuationBreakingIndex.Family
public import JainFirst.Unconditional.ContinuationBreakingIndex.Recentered
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeIndex
public import JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse
public import JainFirst.Unconditional.ContinuationBreakingIndex.OriginalInverse
import all JainFirst.Unconditional.ContinuationBreakingIndex.Slice
import all JainFirst.Unconditional.ContinuationBreakingIndex.Estimate
import all JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation
import all JainFirst.Unconditional.ContinuationBreakingIndex.Uniform
import all JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube
import all JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficients
import all JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
import all JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJetsBound
import all JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJets
import all JainFirst.Unconditional.ContinuationBreakingIndex.Framed
import all JainFirst.Unconditional.ContinuationBreakingIndex.Family
import all JainFirst.Unconditional.ContinuationBreakingIndex.Recentered
import all JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground
import all JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection
import all JainFirst.Unconditional.ContinuationBreakingIndex.NativeIndex
import all JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse
import all JainFirst.Unconditional.ContinuationBreakingIndex.OriginalInverse
import Lean

/-!
# Full originating-declaration audit of continuation recovered-index progress

The inventory below covers every implementation origin of this contribution.
It checks every explicitly named public theorem, definition and result structure
by its original module, export visibility and declaration kind. The result
structure's constructor is included to expose its exact field premises. Every
actual-origin constant, including private and compiler-generated declarations,
is recursively checked for Std3 axioms, and its complete elaborated type is
recorded. The explicit coordinate and section definitions are printed with
their bodies.

This audit certifies the Lean dependencies of the included progress. It does
not assert the complete blueprint action: fixed-datum native realization
still needs its attachment to the original retained Hilbert-parameter atlas
and its native zero neighbourhood before the action can be closed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingIndex.Slice,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Estimate,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Uniform,
    `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube,
    `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficients,
    `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius,
    `JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJetsBound,
    `JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJets,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Framed,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Family,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Recentered,
    `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground,
    `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection,
    `JainFirst.Unconditional.ContinuationBreakingIndex.NativeIndex,
    `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse,
    `JainFirst.Unconditional.ContinuationBreakingIndex.OriginalInverse]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingIndex.phaseOnKernel_bijective, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.kernelPhaseEquiv, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.kernelPhaseEquiv_apply, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.surjective_finrank_ker_one_of_slice, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_slice, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_sliceIso, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.slice_bijective_of_rightInverse_range, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_rightInverse_range, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_derivative_sub_le_of_quadratic_remainder, `JainFirst.Unconditional.ContinuationBreakingIndex.Estimate, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_fderiv_sub_le_of_quadratic_remainder, `JainFirst.Unconditional.ContinuationBreakingIndex.Estimate, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_restriction_sub_le, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.slice_isInvertible_of_norm_sub, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_norm_sub, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_quadratic_remainder, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_uniform_small_neck, `JainFirst.Unconditional.ContinuationBreakingIndex.Uniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fullBoundedValue_smooth_of_core, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_compactValues_le, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fibre_contMDiffOn, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenter_value_add_mem, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenter_compact_add_mem, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_value, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_radius, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_region_add, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_core_add, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_core_iff, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_stripMap, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_map, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_map_zero, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_frame, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_map_at_start, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_map_at_finish, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_continuationPrincipal, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_horizontalDerivative, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recenteredTube_continuationZeroth, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficients, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "definition"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_value, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_radius, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_region_subset, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_core_iff, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_compactValues, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_map, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_map_zero, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shrink_frame, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_coordinateDerivative_le, `JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJetsBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_coordinate_firstJet_bound_of_compact_readout, `JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJetsBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.framed_coordinate_firstJet_bound, `JainFirst.Unconditional.ContinuationBreakingIndex.CoordinateJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.framedSection_index_one_of_small_state, `JainFirst.Unconditional.ContinuationBreakingIndex.Framed, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_framed_family_index_one_neck, `JainFirst.Unconditional.ContinuationBreakingIndex.Family, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_common_index_neck_of_finite, `JainFirst.Unconditional.ContinuationBreakingIndex.Family, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recentered_section_fderiv, `JainFirst.Unconditional.ContinuationBreakingIndex.Recentered, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recentered_section_physical_residual, `JainFirst.Unconditional.ContinuationBreakingIndex.Recentered, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.recentered_section_index_one, `JainFirst.Unconditional.ContinuationBreakingIndex.Recentered, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shiftedCoefficientArgument, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shiftedPrincipal, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shiftedZeroth, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shiftedCoefficientDomain, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shiftedCoefficientDomain_isOpen, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shiftedCoefficientArgument_mem, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shiftedCoefficients_smooth, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "inductive"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_actualCorrectionJetBackground, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shrink_continuationPrincipal, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.shrink_continuationZeroth, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_recenteredFixedCoefficients, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.tube, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.sectionMap, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.stateLinearization, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.tube_region_add, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.tube_core_add, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.tube_map, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.tube_map_zero, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.tube_frame, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.sectionMap_smooth, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.sectionMap_zero, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.hasFDerivAt_sectionMap_zero, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.zeroth_at_zero, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.sectionMap_physical_residual, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.sectionMap_eq_original_on_core, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.sectionMap_eq_original, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.stateLinearization_eq_original_derivative, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_actual_nativeLinearization_of_recovered, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeSection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.mk, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeCoefficientBackground, "constructor"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_actual_nativeLinearization_index_one, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_actual_native_family_index_one_neck, `JainFirst.Unconditional.ContinuationBreakingIndex.NativeIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.sliceEquivOfRightInverse, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.sliceEquivOfRightInverse_apply, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.sliceEquivOfRightInverse_symm_apply, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.sliceEquivOfRightInverse_symm_eq_codRestrict, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.sliceEquivOfRightInverse_included_symm, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_sliceEquivOfRightInverse_symm, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_sliceInverse_le_of_included, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_quadratic_remainder_includedInverse, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_quadratic_remainder_rightInverse, `JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_actual_native_index_one_of_original_rightInverse, `JainFirst.Unconditional.ContinuationBreakingIndex.OriginalInverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.exists_actual_native_index_neck_of_original_rightInverse, `JainFirst.Unconditional.ContinuationBreakingIndex.OriginalInverse, "theorem")]
  unless owners.size == 17 && required.size == 96 do
    throwError "Continuation breaking index complete implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingIndex.kernelPhaseEquiv,
    `JainFirst.Unconditional.ContinuationBreakingIndex.shiftedCoefficientArgument,
    `JainFirst.Unconditional.ContinuationBreakingIndex.shiftedPrincipal,
    `JainFirst.Unconditional.ContinuationBreakingIndex.shiftedZeroth,
    `JainFirst.Unconditional.ContinuationBreakingIndex.shiftedCoefficientDomain,
    `JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.tube,
    `JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.sectionMap,
    `JainFirst.Unconditional.ContinuationBreakingIndex.RecenteredFixedCoefficients.stateLinearization,
    `JainFirst.Unconditional.ContinuationBreakingIndex.sliceEquivOfRightInverse]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation breaking index contract definition absent from inventory: {contractName}"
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
      throwError m!"Duplicate continuation-breaking-index-full implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-breaking-index-full implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-breaking-index-full owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-breaking-index-full owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-breaking-index-full owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationBreakingIndex." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-breaking-index-full source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-breaking-index-full required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-breaking-index-full head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-breaking-index-full public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-breaking-index-full public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-breaking-index-full head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-breaking-index-full head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-breaking-index-full head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-breaking-index-full head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-breaking-index-full head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-breaking-index-full public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_BREAKING_INDEX_FULL_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation breaking index full contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation breaking index full contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation breaking index full contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_BREAKING_INDEX_FULL_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-breaking-index-full actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-breaking-index-full actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-breaking-index-full axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_BREAKING_INDEX_FULL_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_BREAKING_INDEX_FULL_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_BREAKING_INDEX_FULL_TOTAL {summary.compress}"
