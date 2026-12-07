module

public import JainFirst.Pairwise.NativeContinuationEndpointAreaPlanar
public import JainFirst.Pairwise.NativeContinuationEndpointAreaCorrection
public import JainFirst.Pairwise.NativeContinuationEndpointAreaBound
public import JainFirst.Pairwise.NativeContinuationEndpointCaps
public import JainFirst.Pairwise.NativeContinuationEndpointCapsShear
public import JainFirst.Pairwise.NativeContinuationEndpointCapsSelected
public import JainFirst.Pairwise.NativeContinuationEndpointAreaProduct
public import JainFirst.Pairwise.NativeContinuationEndpointAreaVanishing
public import JainFirst.Pairwise.NativeContinuationEndpointCapsApplication
public import JainFirst.Pairwise.NativeContinuationEndpointCapsFamily
public import JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication
public import JainFirst.Pairwise.NativeContinuationEndpointAreaApplication
public import JainFirst.Pairwise.NativeContinuationEndpointAreaFamily
public import JainFirst.Pairwise.NativeContinuationEndpointAreaSelected
public import JainFirst.Pairwise.NativeContinuationEndpointSewnCaps
public import JainFirst.Pairwise.NativeContinuationEndpointSewnArea
public import JainFirst.Pairwise.NativeContinuationEndpointSewnSelected
import all JainFirst.Pairwise.NativeContinuationEndpointAreaPlanar
import all JainFirst.Pairwise.NativeContinuationEndpointAreaCorrection
import all JainFirst.Pairwise.NativeContinuationEndpointAreaBound
import all JainFirst.Pairwise.NativeContinuationEndpointCaps
import all JainFirst.Pairwise.NativeContinuationEndpointCapsShear
import all JainFirst.Pairwise.NativeContinuationEndpointCapsSelected
import all JainFirst.Pairwise.NativeContinuationEndpointAreaProduct
import all JainFirst.Pairwise.NativeContinuationEndpointAreaVanishing
import all JainFirst.Pairwise.NativeContinuationEndpointCapsApplication
import all JainFirst.Pairwise.NativeContinuationEndpointCapsFamily
import all JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication
import all JainFirst.Pairwise.NativeContinuationEndpointAreaApplication
import all JainFirst.Pairwise.NativeContinuationEndpointAreaFamily
import all JainFirst.Pairwise.NativeContinuationEndpointAreaSelected
import all JainFirst.Pairwise.NativeContinuationEndpointSewnCaps
import all JainFirst.Pairwise.NativeContinuationEndpointSewnArea
import all JainFirst.Pairwise.NativeContinuationEndpointSewnSelected
import Lean

/-!
# Actual-origin audit for the full-product continuation endpoint caps

Every declaration originating in the implementation modules is inspected,
including private helpers, projections, recursors and generated declarations.
The recursive axiom allowance is exactly `propext`, `Classical.choice` and
`Quot.sound`. Required public heads must have the recorded literal origin,
export status and declaration kind. Their elaborated types are emitted with
deterministic fingerprints for independent exact-source review.

This audit checks the implementation it imports. It does not assert that a
separate relative-homotopy producer has been attached, or that the downstream
collared class, Maslov comparison or continuation energy bound is proved.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeContinuationEndpointAreaPlanar,
    `JainFirst.Pairwise.NativeContinuationEndpointAreaCorrection,
    `JainFirst.Pairwise.NativeContinuationEndpointAreaBound,
    `JainFirst.Pairwise.NativeContinuationEndpointCaps,
    `JainFirst.Pairwise.NativeContinuationEndpointCapsShear,
    `JainFirst.Pairwise.NativeContinuationEndpointCapsSelected,
    `JainFirst.Pairwise.NativeContinuationEndpointAreaProduct,
    `JainFirst.Pairwise.NativeContinuationEndpointAreaVanishing,
    `JainFirst.Pairwise.NativeContinuationEndpointCapsApplication,
    `JainFirst.Pairwise.NativeContinuationEndpointCapsFamily,
    `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication,
    `JainFirst.Pairwise.NativeContinuationEndpointAreaApplication,
    `JainFirst.Pairwise.NativeContinuationEndpointAreaFamily,
    `JainFirst.Pairwise.NativeContinuationEndpointAreaSelected,
    `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps,
    `JainFirst.Pairwise.NativeContinuationEndpointSewnArea,
    `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Floer.PlanarGraphContinuation.endpointCapShear,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaPlanar, "definition"),
    (`JainFirst.Floer.PlanarGraphContinuation.areaDensity_endpointCapShear,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaPlanar, "theorem"),
    (`JainFirst.Floer.PlanarGraphContinuation.continuous_areaDensity,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaCorrection, "theorem"),
    (`JainFirst.Floer.PlanarGraphContinuation.integral_cap_square_eq_iterated,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaCorrection, "theorem"),
    (`JainFirst.Floer.PlanarGraphContinuation.integral_areaDensity_endpointCapShear,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaCorrection, "theorem"),
    (`JainFirst.Floer.PlanarGraphContinuation.endpointCapAreaCorrection,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaBound, "definition"),
    (`JainFirst.Floer.PlanarGraphContinuation.abs_endpointCapAreaCorrection_le,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaBound, "theorem"),
    (`JainFirst.Floer.PlanarGraphContinuation.abs_endpointCapAreaCorrection_le_two_mul,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaBound, "theorem"),
    (`JainFirst.Floer.PlanarGraphContinuation.exists_uniform_endpointCapAreaCorrection_bound,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaBound, "theorem"),
    (`JainFirst.Floer.PlanarGraphContinuation.tendsto_endpointCapAreaCorrection_zero,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaBound, "theorem"),
    (`JainFirst.Floer.RadialEndpointCapAt,
      `JainFirst.Pairwise.NativeContinuationEndpointCaps, "inductive"),
    (`JainFirst.Floer.radialEndpointCapAt_stripChartCap,
      `JainFirst.Pairwise.NativeContinuationEndpointCaps, "theorem"),
    (`JainFirst.Floer.ContinuationStrip.EndpointCapsAtCharts,
      `JainFirst.Pairwise.NativeContinuationEndpointCaps, "definition"),
    (`JainFirst.Floer.ContinuationStrip.exists_radialEndpointCaps,
      `JainFirst.Pairwise.NativeContinuationEndpointCaps, "theorem"),
    (`JainFirst.Floer.ContinuationStrip.endpointCapsAtCharts_of_witnesses,
      `JainFirst.Pairwise.NativeContinuationEndpointCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedPath,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_endpointShearedPath,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_endpointShearedCap,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_zero,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_one,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_upper,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_lower,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_upper_mem,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_one_eq_pullback,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedPath_eq_pullback_end,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsShear, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.EndpointCapCharts,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsSelected, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_endpointCapCharts_of_actualRates,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_endpointCapCharts_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointCapPlane,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaProduct, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contDiff_endpointCapPlane,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaProduct, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.differentiable_endpointCapPlane,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaProduct, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointCapPlane_endpointShearedCap,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaProduct, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.planeAreaDensity_endpointShearedCap,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaProduct, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_planeAreaDensity_endpointShearedCap,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaProduct, "theorem"),
    (`JainFirst.Floer.eventually_scalar_readback_atInput,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaVanishing, "theorem"),
    (`JainFirst.Floer.eventually_scalar_readback_atOutput,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaVanishing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.EndpointCapAtPaths,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsApplication, "inductive"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsApplication, "inductive"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.fullProductEndpointCaps_of_radial,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_fullEndpointCaps_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndpointCapCharts,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamily, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndpointCapCharts_of_actualRates,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamily, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_endpointCapCharts_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamily, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointClockPullback,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedCap_one_eq_clockPullback,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication, "inductive"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndFullProductEndpointCaps_of_radial,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductCapCharts,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndFullProductCapCharts_of_radialCharts,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_fullEndpointCapCharts_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointCapsFamilyApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.tendsto_area_endpointShearedCap_atInput,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.tendsto_area_endpointShearedCap_atOutput,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.negativeArea,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaApplication, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.positiveArea,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaApplication, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.sheared_area_tendsto,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.exists_small_area_cuts,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.negativeArea,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaFamily, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.positiveArea,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaFamily, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.sheared_area_tendsto,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaFamily, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.exists_small_area_cuts,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaFamily, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SmallSameEndFullProductCapCharts,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaFamily, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.smallSameEndFullProductCapCharts_of_caps,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaFamily, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_smallEndpointCaps_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_smallEndpointCapCharts_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointAreaSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnParameter,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contDiff_endpointSewnParameter,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnParameter_mem_Icc,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnParameter_zero,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnParameter_one,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnPath,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnCap,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnCap_compact,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_endpointSewnCap,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnPath_parameter,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointShearedPath_eq_graphBand,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnPath_lower_eq_graphBand,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.stripChartCap_lower_transverse_plateau,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnCap_attaching,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnCap_centre,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnCap_upper,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endpointSewnCap_lower_mem,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SewnEndpointCapAtPaths,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "inductive"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sewnEndpointCapAtPaths_of_radial,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sewnEndpointCapAtPaths_stripChartCap,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_planeAreaDensity_half_sewing,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.planeAreaDensity_lower_edge_zero,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_planeAreaDensity_endpointSewnCap,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.tendsto_area_endpointSewnCap_atInput,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.tendsto_area_endpointSewnCap_atOutput,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.SewnReadbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.sewn_readbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.negativeSewnArea,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.positiveSewnArea,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.sewn_area_tendsto,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.exists_small_sewn_area_cuts,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_smallSewnEndpointCaps_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointSewnSelected, "theorem")]
  unless owners.size == 17 do
    throwError "Continuation endpoint-cap audit must include exactly seventeen implementation owners"
  unless required.size == 97 do
    throwError "Continuation endpoint-cap audit must require exactly ninety-seven public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 71 do
    throwError "Continuation endpoint-cap audit must require exactly seventy-one public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 21 do
    throwError "Continuation endpoint-cap audit must require exactly twenty-one public definitions"
  unless (required.filter (fun row ↦ row.2.2 == "inductive")).size == 5 do
    throwError "Continuation endpoint-cap audit must require exactly five public inductive heads"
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
      throwError m!"Duplicate continuation endpoint-cap implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation endpoint-cap implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation endpoint-cap owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation endpoint-cap owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation endpoint-cap owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeContinuationEndpoint" then
      unless owners.contains imp.module do
        throwError m!"Imported continuation endpoint-cap source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation endpoint-cap required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation endpoint-cap head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation endpoint-cap public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation endpoint-cap public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation endpoint-cap head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation endpoint-cap head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation endpoint-cap head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation endpoint-cap head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation endpoint-cap head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_ENDPOINT_CAPS_PUBLIC {row.compress}"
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
      throwError m!"Continuation endpoint-cap actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation endpoint-cap actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation endpoint-cap axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_ENDPOINT_CAPS_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_ENDPOINT_CAPS_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_ENDPOINT_CAPS_TOTAL {summary.compress}"
