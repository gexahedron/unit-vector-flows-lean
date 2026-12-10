module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutMovingInjective
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutMovingInjective
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompact
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompact
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutMoving
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutMoving
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative
import all JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy
import Lean

/-!
# Audit of the ten retained readout modules

Acceptance is recorded separately by exact-source fresh compiler evidence and
independent mathematical review. This source file alone asserts no acceptance.

The explicit projection-kind inventory follows the pinned Lean compiler:
safe proof-valued projections are theorems; data and embedded-parent
projections are definitions. Every named field retains an exact kind check.

Every declaration recorded by Lean as originating in an owned module is
inspected, including private and generated constants. Namespace prefixes are
never used to decide ownership. Recursive axiom dependencies use Lean's
collectAxioms mechanism, as in PhaseAuditScan and RegionalReadoutJetsAudit.

The explicit public inventory prints 35 theorem types, seven definition types
and bodies, and two structure types. Structure metadata independently binds
and prints both constructor types and all direct field/projection types, with
parent and flattened-field inventories. GeometricJet alone owns the one
private definition body and six private helper theorem types. Generated and
private declaration totals are obtained from the environment, never guessed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutMovingInjective,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange,
    `JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty,
    `JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompact,
    `JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutMoving,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet,
    `JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "inductive"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "inductive"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.feature_smooth, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.atNativeSolution, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.strictMargin, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.coordinate_smooth, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.feature_firstJet_bound, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.exists_compact_domain, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.readout_of_state, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.readout_firstJet_bound, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.movingReadout_fibre_injective, `JainFirst.Pairwise.NativeSelectedContinuationReadoutMovingInjective, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.vertical_eq_tubeFrame, `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.leftInverse_eq_tubeFrame, `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.chartReadoutFrameChange, `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.chartReadoutFrameChange_eq_frames, `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.chartReadoutFrameChange_leftInverse, `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.chartReadoutFrameChange_mem_lower_plane, `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.chartReadoutFrameChange_mem_upper_plane, `JainFirst.Pairwise.NativeSelectedContinuationReadoutFrameChange, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.NativeRegularAtWithChart, `JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.NativeRegularAtWithChart.toNativeRegularAt, `JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.NativeRegularAtWithChart.mono, `JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.RetainedNativeChart.exists_localRegularParameters_withChartProperty, `JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_dense_nativeRegularAtWithChart_of_retainedCharts, `JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_nativeRegularAtWithChart_of_retainedCharts, `JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_actualCompactContinuation_regularChart_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompact, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_actualMovingContinuation_retainedRegularChart_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutMoving, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutFrameChange_memLp, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutFibreMap, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutFibreMap_leftInverse, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutFibreMap_leftInverse_ae, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutTargetEquiv, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutSourceEquiv, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutSourceEquiv_ae, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutTargetEquiv_ae_frames, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_readout_completedEquivalences_atNativeSolution, `JainFirst.Pairwise.NativeSelectedContinuationReadoutCompletedEquiv, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.continuationReadout_geometricFirstJet, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.continuationReadout_geometricFirstJet_ae, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedContinuationCurrentSpatialSection, `JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedContinuation_section_ae, `JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedContinuation_section_eq_offset, `JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedContinuation_state_fderiv_eq_currentSpatialSection, `JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedContinuation_state_fderiv_ae, `JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.continuationReadout_originalDerivative_intertwines, `JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.continuationReadout_originalDerivative_surjective_iff, `JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy, "theorem")]
  let contractDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.atNativeSolution,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.chartReadoutFrameChange,
    `JainFirst.Pairwise.NativeSelectedContinuationRegularity.NativeRegularAtWithChart,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutFibreMap,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutTargetEquiv,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedReadoutSourceEquiv,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.retainedContinuationCurrentSpatialSection]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointFrozenStripData, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointFrozenStripData_hamiltonian, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointFrozenStripData_structure, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointFrozenStripData_residual, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointFrozenStripData_principal, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointFrozenStripData_zeroth, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.continuationCoefficientFirstJet_eq_pointFrozen, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet, "theorem")]
  let privateContractDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointFrozenStripData]
  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, #[`feature, `readout, `readout_smooth, `background_jet, `fibre_injective, `readout_eq_tube], #[]),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt, `JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry, #[`toChartReadoutGeometry, `core, `physical_firstJet_bound], #[`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry])]

  -- Pinned Lean records safe proof-valued projections as theorems.
  let theoremStructureProjections : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.readout_smooth,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.background_jet,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.fibre_injective,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.readout_eq_tube,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.core,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.physical_firstJet_bound]
  let definitionStructureProjections : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.feature,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ChartReadoutGeometry.readout,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.toChartReadoutGeometry]

  unless owners.size == 10 && required.size == 44 && contractDefinitions.size == 7 &&
      requiredPrivate.size == 7 && privateContractDefinitions.size == 1 &&
      structureContracts.size == 2 && theoremStructureProjections.size == 6 &&
      definitionStructureProjections.size == 3 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 35 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 7 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 2 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 6 do
    throwError "Readout package prospective source inventory changed"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let checkClosed : Name → String → Expr → CommandElabM Unit := fun name part e ↦ do
    if e.hasMVar || e.hasFVar || e.hasLooseBVars then
      throwError m!"Open readout-package {part}: {name}"
  let renderExpr : Name → String → Expr → CommandElabM String := fun name part e ↦ do
    checkClosed name part e
    let rendered ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (1000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr e).pretty (width := 1000000)
    if rendered.contains '⋯' || rendered.contains '…' then
      throwError m!"Incomplete readout-package {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete readout-package {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Readout-package contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Readout-package contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Readout-package contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Readout-package contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Readout-package contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Readout-package contract is not a public head: {name}"
    checkClosed name "type" info.type
    return info
  let emitType : String → Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun tag name owner info extra ↦ do
    let renderedType ← renderExpr name "type" info.type
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType)] ++ extra)
    logInfo m!"READOUT_PACKAGE_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Readout-package body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"READOUT_PACKAGE_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate readout-package implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing readout-package implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Readout-package owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Readout-package owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Readout-package owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the ten-module readout audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Readout-package public body contract is absent from inventory: {contractName}"
  for contractName in privateContractDefinitions do
    unless requiredPrivate.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Readout-package private body contract is absent from inventory: {contractName}"

  -- One pass over all imported constants, grouped by the compiler's origin.
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets

  let mut seenRequired : Array Name := #[]
  let mut printedPublicBodies : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate readout-package required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated readout-package public body inventory"

  let mut seenStructures : Array Name := #[]
  let mut structuralNames : Array Name := #[]
  let mut constructorCount := 0
  let mut directFieldCount := 0
  for (structureName, owner, expectedFields, expectedParents) in structureContracts do
    if seenStructures.contains structureName then
      throwError m!"Duplicate readout-package structure contract: {structureName}"
    seenStructures := seenStructures.push structureName
    unless required.any (fun row ↦ row.1 == structureName && row.2.1 == owner && row.2.2 == "inductive") do
      throwError m!"Readout-package structure is absent from public inventory: {structureName}"
    let some structureInfo := getStructureInfo? fullEnv structureName
      | throwError m!"Readout-package inductive lacks registered structure metadata: {structureName}"
    unless structureInfo.structName == structureName && structureInfo.fieldNames == expectedFields &&
        structureInfo.fieldInfo.size == expectedFields.size do
      throwError m!"Readout-package direct structure fields changed: {structureName}"
    unless structureInfo.parentInfo.map (fun p ↦ p.structName) == expectedParents do
      throwError m!"Readout-package structure parents changed: {structureName}"
    let structureConstant ← checkedInfo structureName owner "inductive" true
    let .inductInfo inductiveValue := structureConstant
      | throwError m!"Readout-package structure is not an inductive: {structureName}"
    let constructorName := structureName ++ `mk
    unless inductiveValue.ctors == [constructorName] do
      throwError m!"Readout-package structure constructor inventory changed: {structureName}"
    let constructorConstant ← checkedInfo constructorName owner "constructor" true
    let .ctorInfo ctorValue := constructorConstant
      | throwError m!"Readout-package constructor has the wrong kind: {constructorName}"
    unless ctorValue.induct == structureName && ctorValue.numFields == expectedFields.size do
      throwError m!"Readout-package constructor belongs to a different structure or field inventory: {constructorName}"
    if structuralNames.contains constructorName then
      throwError m!"Readout-package structural declaration counted twice: {constructorName}"
    structuralNames := structuralNames.push constructorName
    constructorCount := constructorCount + 1
    emitType "STRUCTURE_CTOR" constructorName owner constructorConstant [
      ("structure", toJson structureName.toString),
      ("parameter_count", toJson ctorValue.numParams),
      ("field_count", toJson ctorValue.numFields)]
    let mut parentRows : Array Json := #[]
    for parent in structureInfo.parentInfo do
      unless parent.subobject do
        throwError m!"Readout-package expected an embedded structure parent: {structureName}"
      unless structureInfo.fieldInfo.any (fun field ↦
          field.projFn == parent.projFn && field.subobject? == some parent.structName) do
        throwError m!"Readout-package parent does not match a direct subobject field: {structureName}"
      parentRows := parentRows.push (Json.mkObj [
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("subobject", toJson parent.subobject)])
    for fieldName in structureInfo.fieldNames do
      let some field := getFieldInfo? fullEnv structureName fieldName
        | throwError m!"Missing readout-package direct field metadata: {structureName}.{fieldName}"
      unless field.projFn == structureName ++ fieldName do
        throwError m!"Readout-package direct projection name changed: {structureName}.{fieldName}"
      if let some parentName := field.subobject? then
        unless expectedParents.contains parentName do
          throwError m!"Readout-package unexpected embedded parent field: {field.projFn}"
      let theoremProjection := theoremStructureProjections.contains field.projFn
      let definitionProjection := definitionStructureProjections.contains field.projFn
      if theoremProjection == definitionProjection then
        throwError m!"Readout-package projection lacks one exact reviewed kind: {field.projFn}"
      let expectedKind := if theoremProjection then "theorem" else "definition"
      let fieldConstant ← checkedInfo field.projFn owner expectedKind true
      if structuralNames.contains field.projFn then
        throwError m!"Readout-package structural declaration counted twice: {field.projFn}"
      structuralNames := structuralNames.push field.projFn
      directFieldCount := directFieldCount + 1
      emitType "STRUCTURE_FIELD" field.projFn owner fieldConstant [
        ("structure", toJson structureName.toString),
        ("field", toJson fieldName.toString),
        ("subobject", toJson (field.subobject?.map Name.toString))]
    let structureRow := Json.mkObj [
      ("name", toJson structureName.toString),
      ("module", toJson owner.toString),
      ("constructor", toJson constructorName.toString),
      ("direct_fields", toJson (structureInfo.fieldNames.map Name.toString)),
      ("flattened_fields_with_subobjects", toJson
        ((getStructureFieldsFlattened fullEnv structureName true).map Name.toString)),
      ("parents", toJson parentRows)]
    logInfo m!"READOUT_PACKAGE_STRUCTURE {structureRow.compress}"
  unless constructorCount == 2 && directFieldCount == 9 && structuralNames.size == 11 do
    throwError "Readout-package structure constructor/field totals changed"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  let mut printedPrivateBodies : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  -- In particular, the GeometricJet helpers are not required in other owners.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate readout-package private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Readout-package private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous readout-package private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Readout-package private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
    if privateContractDefinitions.contains userName then
      emitBody name owner info [("user_name", toJson userName.toString)]
      printedPrivateBodies := printedPrivateBodies.push name
  unless printedPrivateBodies.size == privateContractDefinitions.size do
    throwError "Incomplete or duplicated readout-package private body inventory"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut allBodyCount := 0
  let mut allRuleCount := 0
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let modulePrivate := requiredPrivate.filter (fun row ↦ row.2.1 == owner)
    unless names.size >= moduleRequired.size + modulePrivate.size do
      throwError m!"Incomplete readout-package actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Readout-package actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Readout-package actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the readout package: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial readout-package declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing readout-package stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive readout-package axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("required_private", toJson (resolvedPrivate.contains name)),
        ("required_structure_contract", toJson (structuralNames.contains name)),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("type_closed", toJson true),
        ("stored_body_checked", toJson value.isSome),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson (value.map (fun body ↦ (hash body).toNat))),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"READOUT_PACKAGE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_private", toJson modulePrivate.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_structures", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("public_definition_bodies", toJson ((printedPublicBodies.filter names.contains).size)),
      ("private_definition_bodies", toJson ((printedPrivateBodies.filter names.contains).size)),
      ("structure_contracts", toJson ((structuralNames.filter names.contains).size)),
      ("stored_bodies_checked", toJson moduleBodyCount),
      ("recursor_rules_checked", toJson moduleRuleCount),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"READOUT_PACKAGE_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate ++ structuralNames do
    unless allNames.contains name do
      throwError m!"Readout-package printed contract was omitted from the exhaustive scan: {name}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_private", toJson requiredPrivate.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson contractDefinitions.size),
    ("required_structures", toJson structureContracts.size),
    ("structure_constructors", toJson constructorCount),
    ("direct_structure_fields", toJson directFieldCount),
    ("public_definition_bodies", toJson printedPublicBodies.size),
    ("private_definition_bodies", toJson printedPrivateBodies.size),
    ("stored_bodies_checked", toJson allBodyCount),
    ("recursor_rules_checked", toJson allRuleCount),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"READOUT_PACKAGE_TOTAL {summary.compress}"
