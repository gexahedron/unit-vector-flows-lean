module

public import JainFirst.Unconditional.DiscScaleFrames.CompactCoordinate
import all JainFirst.Unconditional.DiscScaleFrames.CompactCoordinate
public import JainFirst.Unconditional.DiscScaleFrames.LocalChart
import all JainFirst.Unconditional.DiscScaleFrames.LocalChart
public import JainFirst.Unconditional.DiscScaleFrames.Main
import all JainFirst.Unconditional.DiscScaleFrames.Main
public import JainFirst.Unconditional.DiscScaleFrames.OrdinaryFeatures
import all JainFirst.Unconditional.DiscScaleFrames.OrdinaryFeatures
public import JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjection
import all JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjection
public import JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjectionSmooth
import all JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjectionSmooth
public import JainFirst.Unconditional.DiscScaleFrames.OrdinarySourceGauge
import all JainFirst.Unconditional.DiscScaleFrames.OrdinarySourceGauge
public import JainFirst.Unconditional.DiscScaleFrames.PhysicalTubeOrdinary
import all JainFirst.Unconditional.DiscScaleFrames.PhysicalTubeOrdinary
public import JainFirst.Unconditional.DiscScaleFrames.PhysicalValues
import all JainFirst.Unconditional.DiscScaleFrames.PhysicalValues
public import JainFirst.Unconditional.DiscScaleFrames.SourceActual
import all JainFirst.Unconditional.DiscScaleFrames.SourceActual
public import JainFirst.Unconditional.DiscScaleFrames.SourceDiagonal
import all JainFirst.Unconditional.DiscScaleFrames.SourceDiagonal
public import JainFirst.Unconditional.DiscScaleFrames.SourceFamily
import all JainFirst.Unconditional.DiscScaleFrames.SourceFamily
public import JainFirst.Unconditional.DiscScaleFrames.SourceTransport
import all JainFirst.Unconditional.DiscScaleFrames.SourceTransport
public import JainFirst.Unconditional.DiscScaleFrames.TargetTransport
import all JainFirst.Unconditional.DiscScaleFrames.TargetTransport
public import JainFirst.Unconditional.DiscScaleFrames.TubeTrine
import all JainFirst.Unconditional.DiscScaleFrames.TubeTrine
import Lean

/-! Exhaustive actual-origin and standard-three-axiom audit of every owned
positive-scale disc-frame declaration, including private and generated heads.
The explicit public API inventory is checked for origin, visibility and kind.
This remains compiler evidence; independent original-contract review is required.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscScaleFrames.CompactCoordinate, #[
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_family_of_fixed_compact_tails, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactDiscCoordinate, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactDiscCoordinate_mem, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactDiscCoordinate_finite, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactDiscCoordinate_ends, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactDiscCoordinate_tails, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_compactDiscCoordinate, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.LocalChart, #[
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily, "inductive"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.source, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.target, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.source_base, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.target_base, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.target_operator_bounds, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.physicalValue_continuous, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.boundary_trace_iff, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.exists_local_window, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.map_continuous, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.Main, #[
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryFrames, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryFrames_source_eq, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.trineFrames, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.trineFrames_source_eq, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.original_disc_scale_frames, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.OrdinaryFeatures, #[
      (`JainFirst.Unconditional.DiscScaleFrames.jointPositiveScaleOrdinaryInsertion, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.contDiffOn_jointPositiveScaleOrdinaryInsertion, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.jointPositiveScaleOrdinaryFeatures, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.contDiffOn_jointPositiveScaleOrdinaryFeatures, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.jointPositiveScaleOrdinaryFeatures_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.jointPositiveScaleOrdinaryFeatures_eq_exterior, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScale_ambient_eq, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjection, #[
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryTraceAxisModule, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryNativeTraceLinear, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleTraceLinear, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleTraceLinear_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleHilbertPlane, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleHilbertPlane_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.contDiffOn_ordinaryPositiveScaleTraceVector, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.contDiffOn_ordinaryPositiveScaleHilbertProjection, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleProjection, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.contDiffOn_ordinaryPositiveScaleProjection, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleProjection_fixed_iff, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleProjection_idempotent, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleProjection_eq_exterior, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleProjectionDs, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.contDiffOn_ordinaryPositiveScaleProjectionDs, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleProjectionDs_eq_deriv, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.ordinaryPositiveScaleProjectionDs_eq_zero_exterior, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjectionSmooth, #[
      (`JainFirst.Unconditional.DiscScaleFrames.contDiffOn_starProjection_of_spanning, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.OrdinarySourceGauge, #[
      (`JainFirst.Unconditional.DiscScaleFrames.exists_ordinaryPositiveScaleTraceBCF, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.positiveScaleOrdinarySourcePlanes, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_positiveScaleOrdinarySourceGauge, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.PhysicalTubeOrdinary, #[
      (`JainFirst.Unconditional.DiscScaleFrames.compactOrdinaryInsertion, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_compactOrdinaryInsertion, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactOrdinaryInsertion_mem, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactOrdinaryInsertion_finite, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactPositiveScaleOrdinaryFeatures, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_compactPositiveScaleOrdinaryFeatures, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactPositiveScaleOrdinaryFeatures_finite, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactPositiveScaleOrdinaryFeatures_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_ordinaryActual_compactTube, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_retainedOrdinary_compactTube, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.PhysicalValues, #[
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport_readValue, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport_physicalValue, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport_boundary_trace_iff, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.measuredValueReader, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_measuredValueReader, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.transportedPhysicalValue, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.transportedPhysicalValue_readback, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.transportedPhysicalValue_operator_difference, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_transportedPhysicalValue, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_transportedPhysicalValue_apply, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.dist_actual_compactValues_le_dist_physicalValues, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_transportedCompactValues, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_transportedMap_of_joint_compactTube, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.SourceActual, #[
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actualOrdinarySourceGauge, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actualOrdinarySourceGauge_exterior, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.ordinarySourceMap, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.ordinarySourceMap_base, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuous_ordinarySourceMap_reader, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinarySourceMap_local_bound, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actualTrineSourceGauge, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actualTrineSourceGauge_exterior, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.trineSourceMap, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.trineSourceMap_base, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuous_trineSourceMap_reader, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_trineSourceMap_local_bound, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.SourceDiagonal, #[
      (`JainFirst.Unconditional.DiscScaleFrames.exists_continuous_sourceDiagonalProfiles, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceDiagonalAmbient, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceDiagonalInverseAmbient, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_sourceDiagonalAmbient, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.SourceFamily, #[
      (`JainFirst.Unconditional.DiscScaleFrames.sourceFamilyForwardAmbient, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceFamilyInverseAmbient, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_sourceFamilyAmbient, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_base, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_forwardAmbient, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_inverseAmbient, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_sourceFamilyMap_reader, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.norm_sourceFamilyMap_le_ambient, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.norm_sourceFamilyMap_inverse_le_ambient, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.exists_sourceFamilyMap_local_bound, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.SourceTransport, #[
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport_native, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport_inverse_native, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport_base, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.sourceTransport_jet_ae, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.TargetTransport, #[
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_flat_readback, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_base, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_symm, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_trans, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_norm, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_inverse_norm, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_operator_bounds, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_inverseTargetTransport_iff, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_inverseTargetTransport_of_joint_centre_support, "theorem")]),
    (`JainFirst.Unconditional.DiscScaleFrames.TubeTrine, #[
      (`JainFirst.Unconditional.DiscScaleFrames.compactTrineFeatures, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_compactTrineFeatures, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.compactTrineFeatures_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_actualTrineCompactTube, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_retainedTrineCompactTube, "theorem")])]
  unless scopes.size == 15 do
    throwError "Disc nonlinear scale audit must check 15 implementation origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated disc scale frame origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc scale frame implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc nonlinear scale origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc nonlinear scale origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc scale frame actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc scale frame required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc scale frame public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc scale frame head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc scale frame head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc scale frame declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc scale frame declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc scale frame axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_SCALE_FRAMES_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_SCALE_FRAMES_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 120 do
    throwError "Disc nonlinear scale audit must check 120 distinct public declaration heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_SCALE_FRAMES_SUMMARY {summary.compress}"
