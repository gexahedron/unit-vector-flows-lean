module

public import JainFirst.Floer.GraphDiscPiSection
public import JainFirst.Floer.GraphDiscCoefficientResidual
public import JainFirst.Floer.GraphDiscSection
public import JainFirst.Floer.GraphConstantDiscSection
public import JainFirst.Floer.GraphConstantDiscSectionChart
public import JainFirst.Floer.GraphConstantRoundSection
public import JainFirst.Floer.GraphDiscRegroupSection
public import JainFirst.Floer.GraphDiscProductSection
public import JainFirst.Floer.GraphCliffordDiscSection
public import JainFirst.Floer.GraphDiscRegroupSectionGeometry
public import JainFirst.Floer.GraphVertexDiscSection
public import JainFirst.Floer.GraphStageDiscSection
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscCoefficientResidual
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphConstantDiscSection
import all JainFirst.Floer.GraphConstantDiscSectionChart
import all JainFirst.Floer.GraphConstantRoundSection
import all JainFirst.Floer.GraphDiscRegroupSection
import all JainFirst.Floer.GraphDiscProductSection
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphVertexDiscSection
import all JainFirst.Floer.GraphStageDiscSection
import Lean

/-! Exhaustive actual-origin inventory, explicit public-head checks and
recursive standard-three-axiom audit of every graph nonlinear section
construction and the original full native-fibre attachments. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphDiscPiSection, #[
      `JainFirst.NativeInterface.V2.graphDiscPiLpJoinL,
      `JainFirst.NativeInterface.V2.graphDiscPiLpJoinL_ae,
      `JainFirst.NativeInterface.V2.graphDiscPiLpSplitL,
      `JainFirst.NativeInterface.V2.graphDiscPiLpSplitL_ae,
      `JainFirst.NativeInterface.V2.graphDiscPiLpEquiv,
      `JainFirst.NativeInterface.V2.graphDiscPiResidual,
      `JainFirst.NativeInterface.V2.graphDiscPiResidual_ae,
      `JainFirst.NativeInterface.V2.graphDiscPiResidual_zero,
      `JainFirst.NativeInterface.V2.graphDiscPiResidual_contDiffOn,
      `JainFirst.NativeInterface.V2.graphDiscPiFrame,
      `JainFirst.NativeInterface.V2.graphDiscPiFrame_apply,
      `JainFirst.NativeInterface.V2.graphDiscPi_mfderivWithin_component,
      `JainFirst.NativeInterface.V2.graphDiscPi_physicalResidual,
      `JainFirst.NativeInterface.V2.graphDiscPiResidual_ae_physical]),
    (`JainFirst.Floer.GraphDiscCoefficientResidual, #[
      `JainFirst.NativeInterface.V2.graphDiscDxL,
      `JainFirst.NativeInterface.V2.graphDiscDyL,
      `JainFirst.NativeInterface.V2.graphDiscDxL_ae,
      `JainFirst.NativeInterface.V2.graphDiscDyL_ae,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientField,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientField_apply,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientResidual,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientResidual_zero,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientResidual_contDiffOn,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientResidual_ae_represented]),
    (`JainFirst.Floer.GraphDiscSection, #[
      `JainFirst.NativeInterface.V2.GraphDiscSection,
      `JainFirst.NativeInterface.V2.exists_graphDiscPiSection,
      `JainFirst.NativeInterface.V2.GraphDiscSection.U,
      `JainFirst.NativeInterface.V2.GraphDiscSection.core,
      `JainFirst.NativeInterface.V2.GraphDiscSection.map,
      `JainFirst.NativeInterface.V2.GraphDiscSection.frame,
      `JainFirst.NativeInterface.V2.GraphDiscSection.residual,
      `JainFirst.NativeInterface.V2.GraphDiscSection.open_U,
      `JainFirst.NativeInterface.V2.GraphDiscSection.zero_core,
      `JainFirst.NativeInterface.V2.GraphDiscSection.core_subset,
      `JainFirst.NativeInterface.V2.GraphDiscSection.core_dense,
      `JainFirst.NativeInterface.V2.GraphDiscSection.map_zero,
      `JainFirst.NativeInterface.V2.GraphDiscSection.tube,
      `JainFirst.NativeInterface.V2.GraphDiscSection.boundary,
      `JainFirst.NativeInterface.V2.GraphDiscSection.core_smooth,
      `JainFirst.NativeInterface.V2.GraphDiscSection.residual_smooth,
      `JainFirst.NativeInterface.V2.GraphDiscSection.residual_zero,
      `JainFirst.NativeInterface.V2.GraphDiscSection.residual_physical]),
    (`JainFirst.Floer.GraphConstantDiscSection, #[
      `JainFirst.NativeInterface.V2.graphDiscChartFrame,
      `JainFirst.NativeInterface.V2.graphDiscChartFrame_apply,
      `JainFirst.NativeInterface.V2.graphDiscChartCoefficient,
      `JainFirst.NativeInterface.V2.graphDiscChartCoefficient_contDiffOn,
      `JainFirst.NativeInterface.V2.graphDiscChart_physicalResidual]),
    (`JainFirst.Floer.GraphConstantDiscSectionChart, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscSection_fromChart,
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscSection_of_totallyReal]),
    (`JainFirst.Floer.GraphConstantRoundSection, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantTrineDiscSection,
      `JainFirst.NativeInterface.V2.exists_graphConstantAntidiagonalDiscSection]),
    (`JainFirst.Floer.GraphDiscRegroupSection, #[
      `JainFirst.NativeInterface.V2.graphDiscRegroupFrame,
      `JainFirst.NativeInterface.V2.graphDiscRegroup_physicalResidual,
      `JainFirst.NativeInterface.V2.exists_graphDiscRegroupSection]),
    (`JainFirst.Floer.GraphDiscProductSection, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscProductSection]),
    (`JainFirst.Floer.GraphCliffordDiscSection, #[
      `JainFirst.NativeInterface.V2.graphCliffordFactorFrame,
      `JainFirst.NativeInterface.V2.graphCliffordFactorResidual,
      `JainFirst.NativeInterface.V2.graphCliffordFactorSection,
      `JainFirst.NativeInterface.V2.exists_graphCliffordDiscSection]),
    (`JainFirst.Floer.GraphDiscRegroupSectionGeometry, #[
      `JainFirst.NativeInterface.V2.graphVertexGroupedStructure,
      `JainFirst.NativeInterface.V2.graphVertexRegroup_symm_mfderiv,
      `JainFirst.NativeInterface.V2.graphVertexGroupedStructure_apply,
      `JainFirst.NativeInterface.V2.graphStageGroupedStructure,
      `JainFirst.NativeInterface.V2.graphStageRegroup_symm_mfderiv,
      `JainFirst.NativeInterface.V2.graphStageGroupedStructure_apply]),
    (`JainFirst.Floer.GraphVertexDiscSection, #[
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineDiscSection,
      `JainFirst.NativeInterface.V2.exists_graphVertexDiscSection,
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreSection]),
    (`JainFirst.Floer.GraphStageDiscSection, #[
      `JainFirst.NativeInterface.V2.exists_graphStageEquatorPairSection,
      `JainFirst.NativeInterface.V2.exists_graphStageDiscSection,
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreSection])]
  unless owners.size == 12 do
    throwError "Graph nonlinear residual audit must have exactly twelve implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph nonlinear residual owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph nonlinear residual implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph product native tube owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph product native tube owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph nonlinear residual actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph nonlinear residual required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph nonlinear residual public head: {name}"
      if isPrivateName name then
        throwError m!"Graph product native tube required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph product native tube public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph nonlinear residual axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_NONLINEAR_RESIDUAL_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_NONLINEAR_RESIDUAL_ORIGIN {summary.compress}"
  unless seenRequired.size == 71 do
    throwError "Graph product native tube audit must check exactly 71 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_NONLINEAR_RESIDUAL_SUMMARY {summary.compress}"
