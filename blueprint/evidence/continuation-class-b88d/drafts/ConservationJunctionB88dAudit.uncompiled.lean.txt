module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalGraphLeafFootprintSeparation
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscOccupiedLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscVacantLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeGeometry
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceUniform
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalGraphLeafFootprintSeparation
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscOccupiedLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscVacantLimit
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceUniform
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry
import Lean

/-! Exhaustive actual-origin audit of the continuation junction contribution.
Fifteen explicit implementation origins and thirty-one public theorem heads
are checked, together with every private and generated declaration.
The actual nearest child, original clocks, finite exception sources and
same selected readouts are retained. The whole vacant-annulus image bound
uses existing shell/power localization. The mixed clearance result does not
claim the remaining parent-mark identification or full forest class assembly.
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
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalGraphLeafFootprintSeparation,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscOccupiedLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscVacantLimit,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceSources,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeGeometry,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceUniform,
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.graph_leaf_pair_distant, `JainFirst.Unconditional.ContinuationLevelClass.OriginalGraphLeafFootprintSeparation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.eventually_disjoint_fixed_graph_leaf_tests, `JainFirst.Unconditional.ContinuationLevelClass.OriginalGraphLeafFootprintSeparation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_readout_all_marks, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingDiscReadoutMarks, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_signed_boundary_common_native_clean_lenses_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.direct_siblings_not_native_ancestor, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.direct_child_path_of_intrusive_parent_lens, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.nearest_direct_child_probe_excludes_intrusive_lens_point, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CylindricalPackedDiscOrderedFences.nearest_direct_child_probe_avoids_occupied_exceptions, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscOccupiedLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_nearest_occupied_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscOccupiedLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_boundary_neck_whole_mark_control, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_open_boundary_graph_neck_whole_mark_control, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_signed_neck_whole_mark_control, `JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeBoundaryNeckWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_vacant_half_annuli_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_vacant_half_annuli_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_disc_vacant_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscVacantLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.radial_probe_band_or_gap, `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_strict_radial_probe_band_or_gap, `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_original_refinement, `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.exists_original_nearest_refinement, `JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_strict_nearest_finite_probe, `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.exists_strict_nearest_direct_child_probe, `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_strict_complex_limit_of_norm, `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.exists_strict_occupied_complex_probe_limit, `JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_zero_site_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.NativePackedMixedZeroSite.nearest_direct_child_probe_avoids_clearance_exceptions, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_locally_uniform_with_sources, `JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.native_lower_exterior_radius_le, `JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.native_upper_exterior_radius_le, `JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.original_boundary_probe_endpoint_ratios_from_slow_cuts, `JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry, "theorem")]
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_JUNCTION_B88D_PUBLIC {row.compress}"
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
        logInfo m!"CONTINUATION_LEVEL_CLASS_JUNCTION_B88D_CONTRACT {contractRow.compress}"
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_JUNCTION_B88D_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_LEVEL_CLASS_JUNCTION_B88D_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_LEVEL_CLASS_JUNCTION_B88D_TOTAL {summary.compress}"
