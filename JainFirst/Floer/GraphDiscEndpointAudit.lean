module

public import JainFirst.Floer.GraphActiveDiscEndpointGeometry
public import JainFirst.Floer.GraphActiveDiscEndpointStageAttachment
public import JainFirst.Floer.GraphActiveDiscEndpointStageFactor
public import JainFirst.Floer.GraphActiveDiscEndpointStageProduct
public import JainFirst.Floer.GraphConstantDiscEndpointBranes
public import JainFirst.Floer.GraphConstantDiscEndpointCoordinates
public import JainFirst.Floer.GraphConstantDiscEndpointEquator
public import JainFirst.Floer.GraphConstantDiscEndpointEquatorPair
public import JainFirst.Floer.GraphConstantDiscEndpointRestriction
public import JainFirst.Floer.GraphConstantDiscEndpointRound
public import JainFirst.Floer.GraphDiscEndpointAcceptance
public import JainFirst.Floer.GraphDiscEndpointAttachment
public import JainFirst.Floer.GraphDiscEndpointBranes
public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphDiscEndpointOrdinary
public import JainFirst.Floer.GraphDiscEndpointPiGeometry
public import JainFirst.Floer.GraphDiscEndpointProductGeometry
public import JainFirst.Floer.GraphDiscEndpointRegroupGeometry
public import JainFirst.Floer.GraphDiscEndpointTangent
public import JainFirst.Floer.GraphDiscEndpointTransportAcceptance
public import JainFirst.Floer.GraphDiscEndpointTransportAmbient
public import JainFirst.Floer.GraphDiscEndpointTransportBounds
public import JainFirst.Floer.GraphDiscEndpointTransportChart
public import JainFirst.Floer.GraphHemisphereDiscEndpointGeometry
public import JainFirst.Floer.GraphHemisphereDiscEndpointReciprocal
public import JainFirst.Floer.GraphStageDiscEndpointAssembly
public import JainFirst.Floer.GraphStageDiscEndpointBraneTangent
public import JainFirst.Floer.GraphStageDiscEndpointCoverage
public import JainFirst.Floer.GraphStageDiscEndpointFactors
public import JainFirst.Floer.GraphVertexDiscEndpointAssembly
public import JainFirst.Floer.GraphVertexDiscEndpointBraneTangent
public import JainFirst.Floer.GraphVertexDiscEndpointCoverage
public import JainFirst.Floer.GraphVertexDiscEndpointFactors
import all JainFirst.Floer.GraphActiveDiscEndpointGeometry
import all JainFirst.Floer.GraphActiveDiscEndpointStageAttachment
import all JainFirst.Floer.GraphActiveDiscEndpointStageFactor
import all JainFirst.Floer.GraphActiveDiscEndpointStageProduct
import all JainFirst.Floer.GraphConstantDiscEndpointBranes
import all JainFirst.Floer.GraphConstantDiscEndpointCoordinates
import all JainFirst.Floer.GraphConstantDiscEndpointEquator
import all JainFirst.Floer.GraphConstantDiscEndpointEquatorPair
import all JainFirst.Floer.GraphConstantDiscEndpointRestriction
import all JainFirst.Floer.GraphConstantDiscEndpointRound
import all JainFirst.Floer.GraphDiscEndpointAcceptance
import all JainFirst.Floer.GraphDiscEndpointAttachment
import all JainFirst.Floer.GraphDiscEndpointBranes
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphDiscEndpointOrdinary
import all JainFirst.Floer.GraphDiscEndpointPiGeometry
import all JainFirst.Floer.GraphDiscEndpointProductGeometry
import all JainFirst.Floer.GraphDiscEndpointRegroupGeometry
import all JainFirst.Floer.GraphDiscEndpointTangent
import all JainFirst.Floer.GraphDiscEndpointTransportAcceptance
import all JainFirst.Floer.GraphDiscEndpointTransportAmbient
import all JainFirst.Floer.GraphDiscEndpointTransportBounds
import all JainFirst.Floer.GraphDiscEndpointTransportChart
import all JainFirst.Floer.GraphHemisphereDiscEndpointGeometry
import all JainFirst.Floer.GraphHemisphereDiscEndpointReciprocal
import all JainFirst.Floer.GraphStageDiscEndpointAssembly
import all JainFirst.Floer.GraphStageDiscEndpointBraneTangent
import all JainFirst.Floer.GraphStageDiscEndpointCoverage
import all JainFirst.Floer.GraphStageDiscEndpointFactors
import all JainFirst.Floer.GraphVertexDiscEndpointAssembly
import all JainFirst.Floer.GraphVertexDiscEndpointBraneTangent
import all JainFirst.Floer.GraphVertexDiscEndpointCoverage
import all JainFirst.Floer.GraphVertexDiscEndpointFactors
import Lean

/-!
# Exhaustive original graph-disc endpoint audit

The inventory is read from the actual environment origins, including all
private auxiliaries and generated declarations of every implementation.
Every listed public mathematical head must be exported by its exact owner.
Recursive dependencies admit only propext, Classical.choice and Quot.sound.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphActiveDiscEndpointGeometry, #[
      `JainFirst.NativeInterface.V2.graphActiveTrineEndpointGeometry_of_chart,
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineIntrinsicEndpointSection_of_chart,
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineIntrinsicEndpointSection]),
    (`JainFirst.Floer.GraphActiveDiscEndpointStageAttachment, #[
      `JainFirst.NativeInterface.V2.exists_graphStageDiscActiveIntrinsicEndpointFactor_of_chart]),
    (`JainFirst.Floer.GraphActiveDiscEndpointStageFactor, #[
      `JainFirst.NativeInterface.V2.exists_graphStageDiscActiveIntrinsicEndpointFactor]),
    (`JainFirst.Floer.GraphActiveDiscEndpointStageProduct, #[
      `JainFirst.NativeInterface.V2.graphStageActiveEquatorEndpointGeometry,
      `JainFirst.NativeInterface.V2.graphStageActivePairEndpointGeometryLeft,
      `JainFirst.NativeInterface.V2.graphStageActivePairEndpointGeometryRight]),
    (`JainFirst.Floer.GraphConstantDiscEndpointBranes, #[
      `JainFirst.NativeInterface.V2.graphConstantDiscEndpointAntidiagonalBrane,
      `JainFirst.NativeInterface.V2.graphConstantDiscEndpointAntidiagonalBrane_support,
      `JainFirst.NativeInterface.V2.graphConstantDiscEndpointAntidiagonalBrane_isSmoothEmbedding,
      `JainFirst.NativeInterface.V2.graphConstantDiscEndpointPairInclusion,
      `JainFirst.NativeInterface.V2.graphConstantDiscEndpointPairInclusion_contMDiff,
      `JainFirst.NativeInterface.V2.norm_mvfderiv_graphConstantDiscEndpointPairInclusion]),
    (`JainFirst.Floer.GraphConstantDiscEndpointCoordinates, #[
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates.endpointBoundaryTangent,
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates.exists_endpointGeometry_restriction]),
    (`JainFirst.Floer.GraphConstantDiscEndpointEquator, #[
      `JainFirst.NativeInterface.V2.graphConstantDiscEndpointEquator_boundaryTangent,
      `JainFirst.NativeInterface.V2.graphCliffordConstantEndpointGeometry,
      `JainFirst.NativeInterface.V2.graphConstantEquatorDiscEndpointGeometry,
      `JainFirst.NativeInterface.V2.exists_graphConstantEquatorDiscEndpointSection]),
    (`JainFirst.Floer.GraphConstantDiscEndpointEquatorPair, #[
      `JainFirst.NativeInterface.V2.graphConstantDiscEndpointEquatorPairBrane_support,
      `JainFirst.NativeInterface.V2.graphConstantEquatorPairDiscEndpointGeometry,
      `JainFirst.NativeInterface.V2.exists_graphConstantEquatorPairDiscEndpointSection]),
    (`JainFirst.Floer.GraphConstantDiscEndpointRestriction, #[
      `JainFirst.NativeInterface.V2.GraphConstantDiscMarkedSection.restrictOpen,
      `JainFirst.NativeInterface.V2.GraphDiscEndpointGeometry.restrictConstantMarkedOpen]),
    (`JainFirst.Floer.GraphConstantDiscEndpointRound, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantTrineDiscEndpointSection,
      `JainFirst.NativeInterface.V2.exists_graphConstantAntidiagonalDiscEndpointSection]),
    (`JainFirst.Floer.GraphDiscEndpointAcceptance, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointAcceptance_of_retainedCoverage,
      `JainFirst.NativeInterface.V2.graphVertexDiscEndpointAcceptance,
      `JainFirst.NativeInterface.V2.graphStageDiscEndpointAcceptance]),
    (`JainFirst.Floer.GraphDiscEndpointAttachment, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointChart_of_retainedSection]),
    (`JainFirst.Floer.GraphDiscEndpointBranes, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointProductBrane,
      `JainFirst.NativeInterface.V2.graphDiscEndpointProductBrane_support,
      `JainFirst.NativeInterface.V2.graphDiscEndpointPiBrane,
      `JainFirst.NativeInterface.V2.graphDiscEndpointPiBrane_support]),
    (`JainFirst.Floer.GraphDiscEndpointGeometry, #[
      `JainFirst.NativeInterface.V2.GraphDiscEndpointGeometry,
      `JainFirst.NativeInterface.V2.GraphDiscPhysicalGeometry.toEndpointGeometry,
      `JainFirst.NativeInterface.V2.GraphDiscEndpointGeometry.toPhysicalGeometry,
      `JainFirst.NativeInterface.V2.GraphDiscEndpointGeometry.restrictOpen,
      `JainFirst.NativeInterface.V2.GraphDiscEndpointGeometry.restrictNativeMarkedOpen]),
    (`JainFirst.Floer.GraphDiscEndpointOrdinary, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointOrdinary_lower,
      `JainFirst.NativeInterface.V2.graphDiscEndpointOrdinary_upper,
      `JainFirst.NativeInterface.V2.graphDiscEndpointOrdinary_finalLowerPullback,
      `JainFirst.NativeInterface.V2.graphDiscEndpointOrdinary_finalLower,
      `JainFirst.NativeInterface.V2.graphDiscEndpointOrdinary_finalUpper,
      `JainFirst.NativeInterface.V2.graphDiscEndpointOrdinary_initialLower,
      `JainFirst.NativeInterface.V2.graphDiscEndpointOrdinary_initialUpper]),
    (`JainFirst.Floer.GraphDiscEndpointPiGeometry, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointPiGeometry,
      `JainFirst.NativeInterface.V2.graphDiscPiPhysicalSlicedSection_endpointGeometry]),
    (`JainFirst.Floer.GraphDiscEndpointProductGeometry, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointProductGeometry]),
    (`JainFirst.Floer.GraphDiscEndpointRegroupGeometry, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointRegroupFrame_apply,
      `JainFirst.NativeInterface.V2.graphDiscEndpointRegroupFrame_symm_apply,
      `JainFirst.NativeInterface.V2.graphDiscEndpointRegroupGeometry]),
    (`JainFirst.Floer.GraphDiscEndpointTangent, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointProductBrane_tangentAt,
      `JainFirst.NativeInterface.V2.graphDiscEndpointPiBrane_mfderiv,
      `JainFirst.NativeInterface.V2.graphDiscEndpointPiBrane_tangentAt]),
    (`JainFirst.Floer.GraphDiscEndpointTransportAcceptance, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointNativeAcceptance,
      `JainFirst.NativeInterface.V2.graphDiscEndpointTransportClass_eq,
      `JainFirst.NativeInterface.V2.graphDiscEndpointImageAcceptance]),
    (`JainFirst.Floer.GraphDiscEndpointTransportAmbient, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointTransportInclusion,
      `JainFirst.NativeInterface.V2.contMDiff_graphDiscEndpointTransportInclusion,
      `JainFirst.NativeInterface.V2.norm_mvfderiv_graphDiscEndpointTransportInclusion,
      `JainFirst.NativeInterface.V2.graphDiscEndpointTransportAmbientOpen,
      `JainFirst.NativeInterface.V2.isOpen_graphDiscEndpointTransportAmbientOpen,
      `JainFirst.NativeInterface.V2.graphDiscEndpointTransportNormalize,
      `JainFirst.NativeInterface.V2.contMDiffOn_graphDiscEndpointTransportNormalize,
      `JainFirst.NativeInterface.V2.graphDiscEndpointTransportInclusion_mem,
      `JainFirst.NativeInterface.V2.graphDiscEndpointTransportNormalize_inclusion]),
    (`JainFirst.Floer.GraphDiscEndpointTransportBounds, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscEndpointTransportDerivative_bound,
      `JainFirst.NativeInterface.V2.exists_graphDiscEndpointTransportFrame_bounds]),
    (`JainFirst.Floer.GraphDiscEndpointTransportChart, #[
      `JainFirst.NativeInterface.V2.graphDiscEndpointChart_transport]),
    (`JainFirst.Floer.GraphHemisphereDiscEndpointGeometry, #[
      `JainFirst.NativeInterface.V2.graphHemisphereEndpointNative_boundary,
      `JainFirst.NativeInterface.V2.graphCliffordActiveEndpointGeometry,
      `JainFirst.NativeInterface.V2.graphCliffordActivePhysicalSlicedEndpointGeometry,
      `JainFirst.NativeInterface.V2.graphCliffordActiveIntrinsicEndpointGeometry]),
    (`JainFirst.Floer.GraphHemisphereDiscEndpointReciprocal, #[
      `JainFirst.NativeInterface.V2.graphHemisphereEndpointReciprocal_tangentAt,
      `JainFirst.NativeInterface.V2.graphHemisphereEndpointReciprocal_frame_tangent,
      `JainFirst.NativeInterface.V2.graphHemisphereEndpointReciprocal_frame_bounds]),
    (`JainFirst.Floer.GraphStageDiscEndpointAssembly, #[
      `JainFirst.NativeInterface.V2.graphStageEndpointSectionOfFactors]),
    (`JainFirst.Floer.GraphStageDiscEndpointBraneTangent, #[
      `JainFirst.NativeInterface.V2.graphStageDiscEndpointEquatorEmbedding,
      `JainFirst.NativeInterface.V2.graphStageDiscEndpointFactorBrane,
      `JainFirst.NativeInterface.V2.graphStageDiscEndpointFactorBrane_mdifferentiable,
      `JainFirst.NativeInterface.V2.graphStageDiscEndpointBrane_tangentAt]),
    (`JainFirst.Floer.GraphStageDiscEndpointCoverage, #[
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreEndpointSection,
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreEndpointSection_intrinsic]),
    (`JainFirst.Floer.GraphStageDiscEndpointFactors, #[
      `JainFirst.NativeInterface.V2.exists_graphStageDiscEndpointSection_of_active,
      `JainFirst.NativeInterface.V2.exists_graphStageDiscEndpointSection]),
    (`JainFirst.Floer.GraphVertexDiscEndpointAssembly, #[
      `JainFirst.NativeInterface.V2.graphVertexEndpointSectionOfFactors]),
    (`JainFirst.Floer.GraphVertexDiscEndpointBraneTangent, #[
      `JainFirst.NativeInterface.V2.graphVertexDiscEndpointFactor_mdifferentiable,
      `JainFirst.NativeInterface.V2.graphVertexDiscEndpointBrane_tangentAt]),
    (`JainFirst.Floer.GraphVertexDiscEndpointCoverage, #[
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreEndpointSection,
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreEndpointSection_intrinsic]),
    (`JainFirst.Floer.GraphVertexDiscEndpointFactors, #[
      `JainFirst.NativeInterface.V2.exists_graphVertexDiscEndpointSection])]
  unless owners.size == 33 do
    throwError "Unexpected graph disc endpoint implementation origin count"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph disc endpoint owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph disc endpoint implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph disc endpoint owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph disc endpoint owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph disc endpoint actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph disc endpoint required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph disc endpoint public head: {name}"
      if isPrivateName name then
        throwError m!"Graph disc endpoint required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph disc endpoint public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph disc endpoint axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_DISC_ENDPOINT_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_DISC_ENDPOINT_ORIGIN {summary.compress}"
  unless seenRequired.size == 93 do
    throwError "Graph disc endpoint audit has the wrong explicit public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_DISC_ENDPOINT_SUMMARY {summary.compress}"
