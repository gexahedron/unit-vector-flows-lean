module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOuterAnnulus
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorReadout
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryReadout
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootNativeReadouts
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceReadout
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideReadout
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootEndpoints
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOrderedSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootReadoutPacket
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootProbeRegimes
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalAllRootExteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOuterAnnulus
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorReadout
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryReadout
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootNativeReadouts
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceReadout
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideReadout
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootEndpoints
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOrderedSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootReadoutPacket
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootProbeRegimes
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonRootJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalAllRootExteriorJunction
import Lean

/-! Exhaustive actual-origin audit of the original level-root junction contribution.
Twenty-six explicit implementation origins and forty-four public theorem
heads are checked, together with every private and generated declaration.
The original maps, root/site labels, frozen payloads and nearest forest
are retained. The final theorem preserves a supplied initial strict clock
and controls every original selected level site outside all its full root
cuts. Finite forest surgery and exact class assembly are not claimed here.
Only propext, Classical.choice and Quot.sound are allowed. Complete compiled
types and recursive axioms are printed, with independent original-contract
and executable-evidence review required before acceptance. -/

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOuterAnnulus,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorReadout,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryReadout,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootNativeReadouts,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceReadout,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideReadout,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootEndpoints,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOrderedSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootReadoutPacket,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootProbeRegimes,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonRootJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalAllRootExteriorJunction]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBubbles.exists_compact_neck_outer_annulus_refinement, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOuterAnnulus, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_neck_outer_annulus_probe_tendsto, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOuterAnnulus, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_readout_of_clean_tests, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorReadout, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_readout_of_clean_tests, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryReadout, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.nearest_original_root_probe_excludes_intrusive_site, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.nearest_root_probe_avoids_exceptions_on_refinement, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootProbeRefinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.root_eq_of_center_difference_zero, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.nearest_at_same_root_is_nearest_all, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.exists_strict_nearest_root_at_label, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_mixed_root_clearance_fences_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_moving_root_ordered_bands_of_dominating_floor_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_native_filled_level_outer_neck_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_outer_neck_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_boundary_outer_neck_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_readout_of_native_maximal_tests, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootNativeReadouts, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_readout_of_native_maximal_tests, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootNativeReadouts, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_root_plane_nearest_occupied_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_root_plane_vacant_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_locally_uniform_of_native_fixed_mass, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceReadout, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_locally_uniform_of_actual_maximality, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceReadout, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_wide_root_readout_with_sources_of_native_tests, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideReadout, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ray_pair_with_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ray_pair_with_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_root_plane_nearest_probe_limit_of_endpoint_ratios, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_actual_boundary_root_sphere_annulus_cut, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootEndpoints, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_original_mixed_root_endpoints_with_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootEndpoints, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_sphere_root_telescope_with_sources_and_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOrderedSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_disc_root_telescope_with_sources_and_annulus, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOrderedSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.original_moving_interior_root_junction_of_actual_maximality, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.boundary_nearest_probe_limit_of_endpoint_ratios, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_boundary_sphere_root_clearance_packet, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootReadoutPacket, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_root_junction_of_actual_maximality, `JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.original_mixed_root_projected_nearest_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.original_mixed_root_clearance_nearest_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_nearest_occupied_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_vacant_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_root_wide_nearest_probe_limit_of_endpoint_ratios, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_root_narrow_nearest_probe_subsequence, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootProbeRegimes, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_root_wide_nearest_probe_subsequence, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootProbeRegimes, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_sphere_root_junction_of_actual_maximality, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_original_root_junction_clock_after, `JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonRootJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_original_root_junction_clock, `JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonRootJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_all_site_root_exterior_junction_clock_after, `JainFirst.Unconditional.ContinuationLevelClass.OriginalAllRootExteriorJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_all_site_root_exterior_junction_clock, `JainFirst.Unconditional.ContinuationLevelClass.OriginalAllRootExteriorJunction, "theorem")]
  let contractDefinitions : Array Name := #[]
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_ROOT_B88D_PUBLIC {row.compress}"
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
        logInfo m!"CONTINUATION_LEVEL_CLASS_ROOT_B88D_CONTRACT {contractRow.compress}"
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_ROOT_B88D_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_LEVEL_CLASS_ROOT_B88D_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_LEVEL_CLASS_ROOT_B88D_TOTAL {summary.compress}"
