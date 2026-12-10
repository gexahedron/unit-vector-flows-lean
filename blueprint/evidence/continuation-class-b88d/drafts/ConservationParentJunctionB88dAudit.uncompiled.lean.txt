module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorNeckWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalPlaneJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentInteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedNarrowProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideBandSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideOccupiedLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideVacantLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideActualProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentZeroJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentBoundaryJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalAllChildExteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneOccupiedUniform
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorNeckWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneVacantWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneVacantWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalPlaneJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentInteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedNarrowProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideBandSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideReadoutSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideOccupiedLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideVacantLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideJunctionProbe
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideActualProbeLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentZeroJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscJunctionProbe
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentBoundaryJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalAllChildExteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction
import Lean

/-! Exhaustive actual-origin audit of the original parent-junction contribution.
Twenty-four explicit implementation origins and thirty-three public theorem
heads are checked, together with every private and generated declaration.
The original maps, source witnesses, marks and nearest forest are retained.
The final theorem gives one common clock for native parent-domain probes
outside all full direct-child cuts. No level-to-root junction or finite
forest class assembly is claimed by this contribution.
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
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneOccupiedUniform,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorNeckWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneVacantWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneVacantWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalPlaneJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentInteriorJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedNarrowProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideBandSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideReadoutSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideOccupiedLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideVacantLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideJunctionProbe,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideActualProbeLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentZeroJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscJunctionProbe,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentBoundaryJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalAllChildExteriorJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_original_readout_with_sources_of_native_clean_mass, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_selected_occupied_plane_lens_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_plane_ghosts_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_interior_neck_whole_mark_control, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorNeckWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_interior_neck_whole_mark_control, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorNeckWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_selected_vacant_plane_padded_mass, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_selected_vacant_plane_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_plane_vacant_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_original_clean_rings_of_native_clean_mass, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_ordered_vacant_whole_mark_of_native_clean_mass, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_occupied_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_vacant_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.original_plane_probe_endpoint_ratios_from_growing_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_probe_limit_of_endpoint_ratios, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_probe_limit_from_growing_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_plane_parent_junction_from_growing_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalPlaneJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_interior_junction_from_growing_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentInteriorJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_parent_locally_uniform_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_parent_and_nearest_probes, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_narrow_nearest_probe_subsequence, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedNarrowProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_packed_mixed_ordered_bands_with_sources_of_dominating_floor, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideBandSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_readout_with_sources_of_native_tests, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideReadoutSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_nearest_occupied_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideOccupiedLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_vacant_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideVacantLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_nearest_probe_limit_of_endpoint_ratios, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideJunctionProbe, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_wide_nearest_probe_subsequence, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideActualProbeLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_zero_junction_from_growing_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentZeroJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_nearest_probe_limit_from_growing_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscJunctionProbe, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_boundary_junction_from_slow_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalDiscParentBoundaryJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_all_edge_junction_clock, `JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_all_child_exterior_junction_clock, `JainFirst.Unconditional.ContinuationLevelClass.OriginalAllChildExteriorJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_affine_moving_probe_mem_strip, `JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_parent_domain_exterior_junction_clock, `JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction, "theorem")]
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_PARENT_B88D_PUBLIC {row.compress}"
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
        logInfo m!"CONTINUATION_LEVEL_CLASS_PARENT_B88D_CONTRACT {contractRow.compress}"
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_PARENT_B88D_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_LEVEL_CLASS_PARENT_B88D_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_LEVEL_CLASS_PARENT_B88D_TOTAL {summary.compress}"
