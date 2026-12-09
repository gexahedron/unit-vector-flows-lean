module

public import JainFirst.Floer.GraphActiveHemisphereIntrinsicEvaluation
public import JainFirst.Floer.GraphConstantDiscIntrinsicAttachment
public import JainFirst.Floer.GraphConstantDiscIntrinsicConstruction
public import JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates
public import JainFirst.Floer.GraphConstantDiscIntrinsicEquatorPair
public import JainFirst.Floer.GraphConstantDiscIntrinsicEvaluation
public import JainFirst.Floer.GraphConstantDiscIntrinsicLift
public import JainFirst.Floer.GraphConstantDiscIntrinsicRound
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometry
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometryBoundary
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometryBounds
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometryRetained
public import JainFirst.Floer.GraphDiscNativeEvaluation
public import JainFirst.Floer.GraphDiscNativeEvaluationIntrinsic
public import JainFirst.Floer.GraphDiscNativeEvaluationPi
public import JainFirst.Floer.GraphDiscNativeEvaluationTransport
public import JainFirst.Floer.GraphDiscPhysicalGeometry
public import JainFirst.Floer.GraphDiscPhysicalGeometryRestriction
public import JainFirst.Floer.GraphDiscRegroupEvaluation
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationActive
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssembly
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssemblyFactors
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAttachment
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationConstruction
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationCoverage
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationProduct
public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationActive
public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationAssembly
public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationConstruction
public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationCoverage
import all JainFirst.Floer.GraphActiveHemisphereIntrinsicEvaluation
import all JainFirst.Floer.GraphConstantDiscIntrinsicAttachment
import all JainFirst.Floer.GraphConstantDiscIntrinsicConstruction
import all JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates
import all JainFirst.Floer.GraphConstantDiscIntrinsicEquatorPair
import all JainFirst.Floer.GraphConstantDiscIntrinsicEvaluation
import all JainFirst.Floer.GraphConstantDiscIntrinsicLift
import all JainFirst.Floer.GraphConstantDiscIntrinsicRound
import all JainFirst.Floer.GraphConstantDiscPhysicalGeometry
import all JainFirst.Floer.GraphConstantDiscPhysicalGeometryBoundary
import all JainFirst.Floer.GraphConstantDiscPhysicalGeometryBounds
import all JainFirst.Floer.GraphConstantDiscPhysicalGeometryRetained
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscNativeEvaluationIntrinsic
import all JainFirst.Floer.GraphDiscNativeEvaluationPi
import all JainFirst.Floer.GraphDiscNativeEvaluationTransport
import all JainFirst.Floer.GraphDiscPhysicalGeometry
import all JainFirst.Floer.GraphDiscPhysicalGeometryRestriction
import all JainFirst.Floer.GraphDiscRegroupEvaluation
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationActive
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssembly
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssemblyFactors
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAttachment
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationConstruction
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationCoverage
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationProduct
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationActive
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationAssembly
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationConstruction
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationCoverage
import Lean

/-!
# Exhaustive audit of original graph-disc intrinsic evaluation

Every declaration originating in each implementation module is checked
recursively, including private auxiliaries and generated declarations.
The expected public mathematical heads are also checked against their
actual implementation owners and exported visibility. Only propext,
Classical.choice and Quot.sound are admitted as recursive axioms.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphActiveHemisphereIntrinsicEvaluation, #[
      `JainFirst.NativeInterface.V2.graphHemisphereCircleCurve_inv,
      `JainFirst.NativeInterface.V2.graphHemisphereNativeMarkedRead,
      `JainFirst.NativeInterface.V2.graphHemisphereNativeMarkedRead_lift,
      `JainFirst.NativeInterface.V2.graphHemisphereNativeMarkedRead_kernel_onto,
      `JainFirst.NativeInterface.V2.graphCliffordActiveNativeEvaluation]),
    (`JainFirst.Floer.GraphConstantDiscIntrinsicAttachment, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscIntrinsicSection_attach]),
    (`JainFirst.Floer.GraphConstantDiscIntrinsicConstruction, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscIntrinsicCoordinates_fromChart,
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscIntrinsicCoordinates_of_totallyReal,
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscIntrinsicSection_of_totallyReal]),
    (`JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates, #[
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates]),
    (`JainFirst.Floer.GraphConstantDiscIntrinsicEquatorPair, #[
      `JainFirst.NativeInterface.V2.graphConstantEquatorDiscMarkedSection_nativeEvaluation,
      `JainFirst.NativeInterface.V2.graphConstantEquatorPairDiscMarkedSection_nativeEvaluation,
      `JainFirst.NativeInterface.V2.exists_graphConstantEquatorPairDiscIntrinsicSection]),
    (`JainFirst.Floer.GraphConstantDiscIntrinsicEvaluation, #[
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates.nativeEvaluation]),
    (`JainFirst.Floer.GraphConstantDiscIntrinsicLift, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscIntrinsicLift_of_readout]),
    (`JainFirst.Floer.GraphConstantDiscIntrinsicRound, #[
      `JainFirst.NativeInterface.V2.graphConstantDiscIntrinsicScalarEquiv,
      `JainFirst.NativeInterface.V2.exists_graphConstantTrineDiscIntrinsicSection,
      `JainFirst.NativeInterface.V2.exists_graphConstantAntidiagonalDiscIntrinsicSection]),
    (`JainFirst.Floer.GraphConstantDiscPhysicalGeometry, #[
      `JainFirst.NativeInterface.V2.graphDiscChartFrame_symm_apply,
      `JainFirst.NativeInterface.V2.graphDiscChart_physicalVariation,
      `JainFirst.NativeInterface.V2.graphConstantDisc_physicalVariation_of_chart]),
    (`JainFirst.Floer.GraphConstantDiscPhysicalGeometryBoundary, #[
      `JainFirst.NativeInterface.V2.graphDiscChartFrame_tangentAt]),
    (`JainFirst.Floer.GraphConstantDiscPhysicalGeometryBounds, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscChartFrame_bounds_on_compact,
      `JainFirst.NativeInterface.V2.exists_graphConstantDisc_frameBounds_restriction]),
    (`JainFirst.Floer.GraphConstantDiscPhysicalGeometryRetained, #[
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates.physicalVariation,
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates.boundaryTangent,
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates.exists_frameBounds,
      `JainFirst.NativeInterface.V2.GraphConstantDiscIntrinsicCoordinates.exists_physicalGeometry_restriction]),
    (`JainFirst.Floer.GraphDiscNativeEvaluation, #[
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation,
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.derivative_eq_fderiv,
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.kernel_fderiv_onto,
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.restrictBase,
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.mapTarget]),
    (`JainFirst.Floer.GraphDiscNativeEvaluationIntrinsic, #[
      `JainFirst.NativeInterface.V2.GraphDiscNativeMarkedSection.intrinsicEvaluation_zeroChart,
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreEvaluatedSection_intrinsic,
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreEvaluatedSection_intrinsic]),
    (`JainFirst.Floer.GraphDiscNativeEvaluationPi, #[
      `JainFirst.NativeInterface.V2.graphDiscPiNativeEvaluation]),
    (`JainFirst.Floer.GraphDiscNativeEvaluationTransport, #[
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.prod,
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.sourceEquiv,
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.reparametrize]),
    (`JainFirst.Floer.GraphDiscPhysicalGeometry, #[
      `JainFirst.NativeInterface.V2.GraphDiscPhysicalGeometry,
      `JainFirst.NativeInterface.V2.GraphDiscSection.restrictOpen,
      `JainFirst.NativeInterface.V2.GraphDiscPhysicalGeometry.restrictOpen,
      `JainFirst.NativeInterface.V2.GraphDiscPhysicalGeometry.restrictRegularOpen]),
    (`JainFirst.Floer.GraphDiscPhysicalGeometryRestriction, #[
      `JainFirst.NativeInterface.V2.GraphDiscNativeMarkedSection.restrictOpen,
      `JainFirst.NativeInterface.V2.GraphDiscPhysicalGeometry.restrictNativeMarkedOpen,
      `JainFirst.NativeInterface.V2.graphDisc_exists_ambientSliceRestriction,
      `JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation.exists_ambientRestriction]),
    (`JainFirst.Floer.GraphDiscRegroupEvaluation, #[
      `JainFirst.NativeInterface.V2.graphDiscRegroupSlicedDerivative_eq]),
    (`JainFirst.Floer.GraphStageDiscIntrinsicEvaluationActive, #[
      `JainFirst.NativeInterface.V2.exists_graphStageDiscActiveIntrinsicFactor]),
    (`JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssembly, #[
      `JainFirst.NativeInterface.V2.graphStageIntrinsicSectionOfFactors]),
    (`JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssemblyFactors, #[
      `JainFirst.NativeInterface.V2.graphStageNativeEvaluationRead,
      `JainFirst.NativeInterface.V2.graphStagePiNativeEvaluation]),
    (`JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAttachment, #[
      `JainFirst.NativeInterface.V2.exists_graphStageDiscActiveIntrinsicFactor_of_chart]),
    (`JainFirst.Floer.GraphStageDiscIntrinsicEvaluationConstruction, #[
      `JainFirst.NativeInterface.V2.exists_graphStageDiscIntrinsicSection_of_active,
      `JainFirst.NativeInterface.V2.exists_graphStageDiscIntrinsicSection]),
    (`JainFirst.Floer.GraphStageDiscIntrinsicEvaluationCoverage, #[
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreIntrinsicSection]),
    (`JainFirst.Floer.GraphStageDiscIntrinsicEvaluationProduct, #[
      `JainFirst.NativeInterface.V2.graphStageEquatorNativeEvaluation,
      `JainFirst.NativeInterface.V2.graphStageActivePairNativeEvaluationLeft,
      `JainFirst.NativeInterface.V2.graphStageActivePairNativeEvaluationRight]),
    (`JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationActive, #[
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineRetainedNativeMarkedSection_of_chart,
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineIntrinsicSection_of_chart,
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineIntrinsicSection]),
    (`JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationAssembly, #[
      `JainFirst.NativeInterface.V2.graphVertexIntrinsicSectionOfFactors]),
    (`JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationConstruction, #[
      `JainFirst.NativeInterface.V2.exists_graphVertexDiscIntrinsicSection]),
    (`JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationCoverage, #[
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreIntrinsicSection])]
  unless owners.size == 30 do
    throwError "Unexpected intrinsic evaluation implementation origin count"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph disc intrinsic evaluation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph disc intrinsic evaluation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph disc intrinsic evaluation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph disc intrinsic evaluation owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph disc intrinsic evaluation actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph disc intrinsic evaluation required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph disc intrinsic evaluation public head: {name}"
      if isPrivateName name then
        throwError m!"Graph disc intrinsic evaluation required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph disc intrinsic evaluation public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph disc intrinsic evaluation axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_DISC_EVALUATION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_DISC_EVALUATION_ORIGIN {summary.compress}"
  unless seenRequired.size == 66 do
    throwError "Graph disc intrinsic evaluation audit has the wrong explicit public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_DISC_EVALUATION_SUMMARY {summary.compress}"
