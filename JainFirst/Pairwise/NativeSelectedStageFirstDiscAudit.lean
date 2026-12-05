module

public import JainFirst.Pairwise.NativeSelectedStageFirstDisc
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckAnchor
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckArea
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckCoordinates
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckFootprint
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGradient
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckHomogeneous
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMass
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMeanValue
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRadial
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangle
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShell
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShellGeometry
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscSource
import all JainFirst.Pairwise.NativeSelectedStageFirstDisc
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckAnchor
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckArea
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckCoordinates
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckFootprint
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGradient
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckHomogeneous
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMass
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMeanValue
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRadial
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangle
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShell
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShellGeometry
import all JainFirst.Pairwise.NativeSelectedStageFirstDiscSource
import Lean

/-! Exhaustive actual-origin, exported-head, declaration-kind and recursive
standard-three-axiom audit of the actual ordinary first-disc selection,
original critical source and constructed node/neck package. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.firstDiscClass, `JainFirst.Pairwise.NativeSelectedStageFirstDisc, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.firstDiscClass_lower, `JainFirst.Pairwise.NativeSelectedStageFirstDisc, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.firstDiscClass_upper, `JainFirst.Pairwise.NativeSelectedStageFirstDisc, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.physicalFirstBubble_is_minimal_disc, `JainFirst.Pairwise.NativeSelectedStageFirstDisc, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.ordinaryStage_indexTwo_selected_firstDisc, `JainFirst.Pairwise.NativeSelectedStageFirstDisc, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.firstDisc_rescaling_convergence, `JainFirst.Pairwise.NativeSelectedStageFirstDisc, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.normalizedSource_polygonClass, `JainFirst.Pairwise.NativeSelectedStageFirstDisc, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource_outer_anchor_tendsto, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckAnchor, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.disc_unit_annulus_subset_fixedFootprint_compl, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckArea, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.exists_homogeneous_annulus_area_small, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckArea, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalCoordinates.stripIntegral_eq_complexDensity_preimage, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckCoordinates, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalCoordinates.exists_strip_smallEnergy_complex_independent_boundaries, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckCoordinates, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.fixedFootprint_dist_center_le, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckFootprint, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.ball_quarter_dist_subset_fixedFootprint_compl, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckFootprint, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.disc_unit_boundaryAffine_dist_center, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckFootprint, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource_complexDensity, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource_energy, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource_complexMap, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource_small_fixed_exterior, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource_shell_image_small, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstBubble_scaled_gradient_small, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGradient, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.homogeneousSource_neck_small, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckHomogeneous, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_radial_neck, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_marked_node, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_neckControl, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_attachment, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstBubble_small_fixed_exterior, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMass, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.ordinaryStage_smallEnergy_complex_derivative, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMeanValue, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.PhysicalRadialNeckControl, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRadial, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalRadialNeckControl_of_homogeneous, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRadial, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_marked_node_of_radial, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRadial, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.PhysicalDiscNeckControl, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangle, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_neckControl_of_radial, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangle, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalUnitCoordinate, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalUnitCoordinate_halfPlane, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalUnitCoordinate_read, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalUnitCoordinate_norm, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalDiscExterior_radius_le, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalSquareRead, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCritical_finiteStripParameter, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalSquareRead_node, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.trineCriticalSquareRead_continuousAt, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_shell_image_small, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShell, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.halfAnnulus_norm_sub_le_of_uniform_derivative, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShellGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.halfAnnulus_norm_sub_le_of_scaled_derivative, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShellGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry.boundaryAffine_unit_readout_derivative, `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShellGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.criticalBoundaryProfile_of_selected, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.shiftedSource, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.principalStrip, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, false),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.principalStrip_map, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.principalStrip_stationary, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.principalStrip_polygonClass_zero, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.shiftedSource_energy, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.shiftedSource_polygonClass, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.shiftedSource_local_convergence, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstBubble_full_area, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true),
    (`JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.exists_physicalFirstDisc, `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource, true)]
  unless required.size == 58 do
    throwError "Ordinary first-disc required-head inventory count mismatch"
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedStageFirstDisc,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckAnchor,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckArea,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckCoordinates,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckFootprint,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGradient,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckHomogeneous,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMain,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMass,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMeanValue,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRadial,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangle,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShell,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShellGeometry,
    `JainFirst.Pairwise.NativeSelectedStageFirstDiscSource]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary first-disc implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary first-disc owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary first-disc owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Ordinary first-disc actual-origin inventory is empty: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, isTheorem) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate ordinary first-disc public head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported ordinary first-disc public head: {name}"
      if isPrivateName name then
        throwError m!"Required ordinary first-disc head is private: {name}"
      unless names.contains name do
        throwError m!"Required ordinary first-disc head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
        unless isTheorem do throwError m!"Required ordinary first-disc definition is a theorem: {name}"
      | some (.defnInfo _) =>
        if isTheorem then throwError m!"Required ordinary first-disc theorem is a definition: {name}"
      | _ => throwError m!"Unexpected ordinary first-disc declaration kind: {name}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary first-disc axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun row ↦ row.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_FIRST_DISC_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson ownerRequired.size),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_FIRST_DISC_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Ordinary first-disc required-head inventory has an unrecognized owner"
