module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionGerm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCore
public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails
public import JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompact
public import JainFirst.Pairwise.NativeRelativeContinuationSectionFamily
public import JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingFreeze
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
import all JainFirst.Pairwise.NativeRelativeContinuationSectionGerm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCore
import all JainFirst.Pairwise.NativeRelativeContinuationSectionTails
import all JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompact
import all JainFirst.Pairwise.NativeRelativeContinuationSectionFamily
import all JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingFreeze
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMoving
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
import Lean

/-!
# Exhaustive origin and recursive axiom audit for relative continuation sections

Every declaration originating in the listed implementation modules is audited,
including private and generated declarations. Each required public head retains
its actual origin, exported visibility and declaration kind. Recursive axioms
are restricted to the three standard Lean axioms.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionGerm, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.spatialRelativeSection_parameter_at_center_uncut_of_eventuallyEq, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionCore, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_section_realizes, "theorem"),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_section_jointAtCenter, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionTails, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.sourceTails, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.abs_neck_add_one_le, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.autonomous_exact, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.residual_eq_of_exact, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_identity_of_nonpos, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_exact_common_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_exact_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_residual_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_exact_common_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_exact_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_residual_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_clock_common_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_compactClock_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_profile_local_tails, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_geometricDerivative_isFredholm, "theorem"),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_geometricDerivative_index, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.hasDerivAt_clock_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.deriv_clock_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.deriv_clock_parameter_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.deriv_clock_parameter_zero_pos, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.hasDerivAt_compactClock_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_compactClock_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.continuous_compactClock, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeClock, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeClock_reference, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeClock_upper, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeClock_chordStart, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeClock_chordFinish, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.continuous_sectionGaugeClock, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeClock_add, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeClock_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiff_sectionGaugeClock_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contDiffOn_sectionGaugeClock_spatial, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.hasDerivAt_sectionGaugeClock_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.deriv_sectionGaugeClock_parameter_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_reference, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_upper, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_chordStart, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_chordFinish, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_sphere_factors, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_comp, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_inverse, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.contMDiff_sectionGaugeMotion_parameter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugeMotion_lower_iff, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.hasDerivAt_sectionGaugeMotion_im, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_reference, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_chords, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_upper, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_lower_iff, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_comp, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_inverse, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.sectionGaugePhysicalMap_jointSmooth, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompact, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationZerothResidualInFrame_eq_of_exactData, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactNeckNeighborhood, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactNeckNeighborhood_mem_nhds, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.mem_sourceTails_of_le_abs, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_coefficient_freeze, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_section_realizes, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_stateDerivative_native, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_section_jointAtCenter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_geometric_hasFDerivAt, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_geometricDerivative_isFredholm, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_geometricDerivative_index, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionFamily, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_gaugeSection_realizes, "theorem"),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_gaugeSection_jointAtCenter, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.postcomposeContinuationGauge_frame_eq_of_identity, "theorem"),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.postcomposeContinuationGauge_zeroth_eq_of_eventually_identity, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeContinuationTubeGauge, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeContinuationTubeGauge_action, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_value, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_fullBoundedValue, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_radius, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_core, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_region, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_compactTube, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_map_apply, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_map, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_map_reference, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_chords, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_upper, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_lower_iff, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeMovingTube_jointSmooth_core, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionMovingFreeze, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.relativeContinuationTubeGauge_eventually_identity, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.moving_gaugeZeroth_local_tails, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionMoving, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.movingNeckNeighborhood, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.movingNeckNeighborhood_mem_nhds, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_coefficient_freeze, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_section_realizes, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_stateDerivative_native, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_section_jointAtCenter, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_geometric_hasFDerivAt, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_geometricDerivative_isFredholm, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_geometricDerivative_index, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.parameterAmbientStructure, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.parameterAmbientHamiltonian, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.contDiffOn_parameterAmbientStructure, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.contDiffOn_parameterAmbientHamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.parameterPrincipal, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.parameterZeroth, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.contDiffOn_parameterCoefficients, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.parameterCoefficients_match_native, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_coefficients_of_retained_readout, "theorem")])]
  unless owners.size == 12 do
    throwError "Unexpected relative-section origin count"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate implementation origin: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Origin is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Origin is not a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin inventory: {owner}"
    for (name, requiredKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported required public head: {name}"
      if isPrivateName name then
        throwError m!"Required public head is private: {name}"
      unless names.contains name do
        throwError m!"Required public head has the wrong actual origin: {name}"
      let actualKind ← match fullEnv.find? name with
        | some (.thmInfo _) => pure "theorem"
        | some (.defnInfo _) => pure "definition"
        | some (.inductInfo _) => pure "inductive"
        | _ => throwError m!"Unexpected declaration kind for required head: {name}"
      unless actualKind == requiredKind do
        throwError m!"Wrong declaration kind for {name}: {actualKind}, expected {requiredKind}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_RELATIVE_SECTION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_RELATIVE_SECTION_ORIGIN {summary.compress}"
  unless seenRequired.size == 111 do
    throwError "Unexpected required public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_RELATIVE_SECTION_SUMMARY {summary.compress}"
