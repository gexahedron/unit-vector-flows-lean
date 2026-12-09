module

public import JainFirst.Floer.GraphRegroupingActiveGeometryCircle
public import JainFirst.Floer.GraphRegroupingActiveGeometryStageAttachment
public import JainFirst.Floer.GraphRegroupingActiveGeometryTrine
public import JainFirst.Floer.GraphRegroupingBraneTangent
public import JainFirst.Floer.GraphRegroupingConstantGeometry
public import JainFirst.Floer.GraphRegroupingConstantPairGeometry
public import JainFirst.Floer.GraphRegroupingConstantRoundGeometry
public import JainFirst.Floer.GraphRegroupingDiscEndpointConstruction
public import JainFirst.Floer.GraphRegroupingEndpointAssembly
public import JainFirst.Floer.GraphRegroupingPhysicalClauses
public import JainFirst.Floer.GraphRegroupingPhysicalPi
public import JainFirst.Floer.GraphRegroupingPhysicalProduct
public import JainFirst.Floer.GraphRegroupingPhysicalRegroup
public import JainFirst.Floer.GraphRegroupingStageActiveGeometry
public import JainFirst.Floer.GraphRegroupingStageConstantEquatorGeometry
public import JainFirst.Floer.GraphRegroupingStageGeometryAssembly
public import JainFirst.Floer.GraphRegroupingStageGeometryBranes
public import JainFirst.Floer.GraphRegroupingStageGeometryConstruction
public import JainFirst.Floer.GraphRegroupingStageGeometryCoverage
public import JainFirst.Floer.GraphRegroupingVertexGeometryAssembly
public import JainFirst.Floer.GraphRegroupingVertexGeometryConstruction
public import JainFirst.Floer.GraphRegroupingVertexGeometryCoverage
import all JainFirst.Floer.GraphRegroupingActiveGeometryCircle
import all JainFirst.Floer.GraphRegroupingActiveGeometryStageAttachment
import all JainFirst.Floer.GraphRegroupingActiveGeometryTrine
import all JainFirst.Floer.GraphRegroupingBraneTangent
import all JainFirst.Floer.GraphRegroupingConstantGeometry
import all JainFirst.Floer.GraphRegroupingConstantPairGeometry
import all JainFirst.Floer.GraphRegroupingConstantRoundGeometry
import all JainFirst.Floer.GraphRegroupingDiscEndpointConstruction
import all JainFirst.Floer.GraphRegroupingEndpointAssembly
import all JainFirst.Floer.GraphRegroupingPhysicalClauses
import all JainFirst.Floer.GraphRegroupingPhysicalPi
import all JainFirst.Floer.GraphRegroupingPhysicalProduct
import all JainFirst.Floer.GraphRegroupingPhysicalRegroup
import all JainFirst.Floer.GraphRegroupingStageActiveGeometry
import all JainFirst.Floer.GraphRegroupingStageConstantEquatorGeometry
import all JainFirst.Floer.GraphRegroupingStageGeometryAssembly
import all JainFirst.Floer.GraphRegroupingStageGeometryBranes
import all JainFirst.Floer.GraphRegroupingStageGeometryConstruction
import all JainFirst.Floer.GraphRegroupingStageGeometryCoverage
import all JainFirst.Floer.GraphRegroupingVertexGeometryAssembly
import all JainFirst.Floer.GraphRegroupingVertexGeometryConstruction
import all JainFirst.Floer.GraphRegroupingVertexGeometryCoverage
import Lean

/-! Exhaustive actual-origin audit of the complete original graph-disc
endpoint construction. Includes all private/generated declarations in
all implementation owners, checks every explicit public contract at its
actual owner, and recursively permits only the standard three axioms. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphRegroupingActiveGeometryCircle, #[
      `JainFirst.NativeInterface.V2.graphRegroupingCliffordFactor_tangent,
      `JainFirst.NativeInterface.V2.graphRegroupingCliffordFactor_variation,
      `JainFirst.NativeInterface.V2.graphRegroupingCliffordFactor_frameBounds,
      `JainFirst.NativeInterface.V2.graphRegroupingCliffordFactor_geometry]),
    (`JainFirst.Floer.GraphRegroupingActiveGeometryStageAttachment, #[
      `JainFirst.NativeInterface.V2.exists_graphRegroupingStageActiveRetainedIntrinsicFactor_of_chart,
      `JainFirst.NativeInterface.V2.graphRegroupingStageActive_geometry_of_retained]),
    (`JainFirst.Floer.GraphRegroupingActiveGeometryTrine, #[
      `JainFirst.NativeInterface.V2.graphRegroupingTrineEndpointBrane_support,
      `JainFirst.NativeInterface.V2.graphRegroupingTrineEndpointBrane_tangentAt,
      `JainFirst.NativeInterface.V2.graphRegroupingActiveTrineSlicedSection,
      `JainFirst.NativeInterface.V2.graphRegroupingActiveTrineSlicedSection_geometry,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingActiveTrineSlicedSection_geometry,
      `JainFirst.NativeInterface.V2.graphRegroupingActiveTrine_geometry_of_retained,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingActiveTrineIntrinsicSection_geometry]),
    (`JainFirst.Floer.GraphRegroupingBraneTangent, #[
      `JainFirst.NativeInterface.V2.graphRegrouping_tangentAt_of_support_eq,
      `JainFirst.NativeInterface.V2.GraphRegroupingPhysicalClauses.of_support_eq]),
    (`JainFirst.Floer.GraphRegroupingConstantGeometry, #[
      `JainFirst.NativeInterface.V2.GraphConstantDiscMarkedSection.regroupingSupportEq,
      `JainFirst.NativeInterface.V2.GraphConstantDiscMarkedSection.regroupingSupportEq_physical,
      `JainFirst.NativeInterface.V2.GraphConstantDiscMarkedSection.regroupingSupportEq_evaluation,
      `JainFirst.NativeInterface.V2.GraphConstantDiscMarkedSection.regroupingRestrictOpen,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingConstantIntrinsicGeometry]),
    (`JainFirst.Floer.GraphRegroupingConstantPairGeometry, #[
      `JainFirst.NativeInterface.V2.graphRegroupingConstantPair_factor_core_mem,
      `JainFirst.NativeInterface.V2.graphRegroupingConstantPair_factor_mem,
      `JainFirst.NativeInterface.V2.graphRegroupingConstantPair_boundary_tangent,
      `JainFirst.NativeInterface.V2.graphRegroupingConstantPair_state_variation,
      `JainFirst.NativeInterface.V2.graphRegroupingConstantPair_frame_bounds,
      `JainFirst.NativeInterface.V2.graphRegroupingConstantPair_physicalClauses]),
    (`JainFirst.Floer.GraphRegroupingConstantRoundGeometry, #[
      `JainFirst.NativeInterface.V2.graphRegroupingAntidiagonalBrane,
      `JainFirst.NativeInterface.V2.graphRegroupingAntidiagonalBrane_support,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingConstantTrineGeometry,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingConstantAntidiagonalGeometry]),
    (`JainFirst.Floer.GraphRegroupingDiscEndpointConstruction, #[
      `JainFirst.NativeInterface.V2.graphRegroupingVertexDiscEndpointAcceptance,
      `JainFirst.NativeInterface.V2.graphRegroupingStageDiscEndpointAcceptance]),
    (`JainFirst.Floer.GraphRegroupingEndpointAssembly, #[
      `JainFirst.NativeInterface.V2.graphRegrouping_endpointAcceptance_of_sections]),
    (`JainFirst.Floer.GraphRegroupingPhysicalClauses, #[
      `JainFirst.NativeInterface.V2.GraphRegroupingPhysicalClauses,
      `JainFirst.NativeInterface.V2.GraphRegroupingPhysicalClauses.ofCanonical,
      `JainFirst.NativeInterface.V2.GraphRegroupingPhysicalClauses.toCanonical]),
    (`JainFirst.Floer.GraphRegroupingPhysicalPi, #[
      `JainFirst.NativeInterface.V2.graphRegroupingPiBrane,
      `JainFirst.NativeInterface.V2.graphRegroupingPiBrane_support,
      `JainFirst.NativeInterface.V2.graphRegroupingPiBrane_tangentAt,
      `JainFirst.NativeInterface.V2.graphRegroupingPiBrane_isSmoothEmbedding,
      `JainFirst.NativeInterface.V2.graphRegroupingPi_factor_core_mem,
      `JainFirst.NativeInterface.V2.graphRegroupingPi_factor_mem,
      `JainFirst.NativeInterface.V2.graphRegroupingPi_boundary_tangent,
      `JainFirst.NativeInterface.V2.graphRegroupingPi_state_variation,
      `JainFirst.NativeInterface.V2.graphRegroupingPi_frame_bounds,
      `JainFirst.NativeInterface.V2.graphRegroupingPi_physicalClauses]),
    (`JainFirst.Floer.GraphRegroupingPhysicalProduct, #[
      `JainFirst.NativeInterface.V2.graphRegroupingProductBrane,
      `JainFirst.NativeInterface.V2.graphRegroupingProductBrane_isSmoothEmbedding,
      `JainFirst.NativeInterface.V2.graphRegroupingProductBrane_support,
      `JainFirst.NativeInterface.V2.graphRegrouping_tangentAt_iff,
      `JainFirst.NativeInterface.V2.graphRegroupingProductBrane_tangentAt,
      `JainFirst.NativeInterface.V2.graphRegroupingProduct_factor_core_mem,
      `JainFirst.NativeInterface.V2.graphRegroupingProduct_factor_mem,
      `JainFirst.NativeInterface.V2.graphRegroupingProduct_represented,
      `JainFirst.NativeInterface.V2.graphRegroupingProduct_boundary_tangent,
      `JainFirst.NativeInterface.V2.graphRegroupingProduct_state_variation,
      `JainFirst.NativeInterface.V2.graphRegroupingProduct_frame_bounds,
      `JainFirst.NativeInterface.V2.graphRegroupingProduct_physicalClauses,
      `JainFirst.NativeInterface.V2.graphRegroupingProductLeft_physicalClauses,
      `JainFirst.NativeInterface.V2.graphRegroupingProductRight_physicalClauses]),
    (`JainFirst.Floer.GraphRegroupingPhysicalRegroup, #[
      `JainFirst.NativeInterface.V2.graphRegroupingPullbackBrane,
      `JainFirst.NativeInterface.V2.graphRegroupingPullbackBrane_isSmoothEmbedding,
      `JainFirst.NativeInterface.V2.graphRegroupingPullbackBrane_support,
      `JainFirst.NativeInterface.V2.graphRegroupingPullbackBrane_tangentAt,
      `JainFirst.NativeInterface.V2.graphRegroupingFrame_eq,
      `JainFirst.NativeInterface.V2.graphRegroupingRegroup_represented,
      `JainFirst.NativeInterface.V2.graphRegroupingRegroup_boundary_tangent,
      `JainFirst.NativeInterface.V2.graphRegroupingRegroup_state_variation,
      `JainFirst.NativeInterface.V2.graphRegroupingRegroup_frame_bounds,
      `JainFirst.NativeInterface.V2.graphRegroupingRegroup_physicalClauses]),
    (`JainFirst.Floer.GraphRegroupingStageActiveGeometry, #[
      `JainFirst.NativeInterface.V2.exists_graphRegroupingStageActiveGeometry_of_chart,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingStageActiveGeometry]),
    (`JainFirst.Floer.GraphRegroupingStageConstantEquatorGeometry, #[
      `JainFirst.NativeInterface.V2.graphRegroupingStageConstantEquator_geometry,
      `JainFirst.NativeInterface.V2.graphRegroupingStageConstantEquatorPair_geometry,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingStageConstantEquatorPairGeometry]),
    (`JainFirst.Floer.GraphRegroupingStageGeometryAssembly, #[
      `JainFirst.NativeInterface.V2.graphRegroupingStageGeometrySectionOfFactors]),
    (`JainFirst.Floer.GraphRegroupingStageGeometryBranes, #[
      `JainFirst.NativeInterface.V2.graphRegroupingStageEquator_isSmoothEmbedding,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEquatorPairBrane,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEquatorPairBrane_support,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEquatorPairBrane_isSmoothEmbedding,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEdgeBrane,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEdgeBrane_isManifold,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEdgeBrane_boundaryless,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEdgeBrane_isSmoothEmbedding,
      `JainFirst.NativeInterface.V2.graphRegroupingStageEdgeBrane_support,
      `JainFirst.NativeInterface.V2.graphRegroupingStage_inverse_mfderiv]),
    (`JainFirst.Floer.GraphRegroupingStageGeometryConstruction, #[
      `JainFirst.NativeInterface.V2.exists_graphRegroupingStageGeometrySection_of_active,
      `JainFirst.NativeInterface.V2.exists_graphRegroupingStageGeometrySection]),
    (`JainFirst.Floer.GraphRegroupingStageGeometryCoverage, #[
      `JainFirst.NativeInterface.V2.exists_graphRegroupingStageNativeFibreGeometrySection]),
    (`JainFirst.Floer.GraphRegroupingVertexGeometryAssembly, #[
      `JainFirst.NativeInterface.V2.graphRegroupingVertexGeometrySectionOfFactors]),
    (`JainFirst.Floer.GraphRegroupingVertexGeometryConstruction, #[
      `JainFirst.NativeInterface.V2.exists_graphRegroupingVertexGeometrySection]),
    (`JainFirst.Floer.GraphRegroupingVertexGeometryCoverage, #[
      `JainFirst.NativeInterface.V2.exists_graphRegroupingVertexNativeFibreGeometrySection])]
  unless owners.size == 22 do
    throwError "Unexpected regrouping endpoint implementation origin count"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph disc regrouping endpoint owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph disc regrouping endpoint implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph disc regrouping endpoint owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph disc regrouping endpoint owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph disc regrouping endpoint actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph disc regrouping endpoint required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph disc regrouping endpoint public head: {name}"
      if isPrivateName name then
        throwError m!"Graph disc regrouping endpoint required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph disc regrouping endpoint public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph disc regrouping endpoint axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_REGROUPING_ENDPOINT_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_REGROUPING_ENDPOINT_ORIGIN {summary.compress}"
  unless seenRequired.size == 92 do
    throwError "Graph disc regrouping endpoint audit has the wrong explicit public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_REGROUPING_ENDPOINT_SUMMARY {summary.compress}"
