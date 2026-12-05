module

public import JainFirst.Pairwise.NativeBaseStageLocalRegularity
import all JainFirst.Pairwise.NativeBaseStageLocalRegularity
public import JainFirst.Pairwise.NativeBaseStageProductDerivative
import all JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Pairwise.NativeBaseStageComplexCoordinates
import all JainFirst.Pairwise.NativeBaseStageComplexCoordinates
public import JainFirst.Pairwise.NativeBaseStageProductFrame
import all JainFirst.Pairwise.NativeBaseStageProductFrame
public import JainFirst.Pairwise.NativeBaseStageMapVariation
import all JainFirst.Pairwise.NativeBaseStageMapVariation
public import JainFirst.Pairwise.NativeBaseStageSectionRealized
import all JainFirst.Pairwise.NativeBaseStageSectionRealized
public import JainFirst.Pairwise.NativeBaseStageRegularProduct
import all JainFirst.Pairwise.NativeBaseStageRegularProduct
public import JainFirst.Pairwise.OrdinaryStageBaseTubeRadius
import all JainFirst.Pairwise.OrdinaryStageBaseTubeRadius
public import JainFirst.Pairwise.OrdinaryStageBaseTubeGeometry
import all JainFirst.Pairwise.OrdinaryStageBaseTubeGeometry
public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedJets
import all JainFirst.Pairwise.OrdinaryStageBaseNormalizedJets
public import JainFirst.Pairwise.OrdinaryStageBaseTubularChart
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart
public import JainFirst.Pairwise.OrdinaryStageBaseBoundaryTangents
import all JainFirst.Pairwise.OrdinaryStageBaseBoundaryTangents
public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual
import all JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual
public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedTrace
import all JainFirst.Pairwise.OrdinaryStageBaseNormalizedTrace
public import JainFirst.Pairwise.OrdinaryStageBaseFrameBounds
import all JainFirst.Pairwise.OrdinaryStageBaseFrameBounds
public import JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral
import all JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral
public import JainFirst.Pairwise.OrdinaryStageBaseJointWeight
import all JainFirst.Pairwise.OrdinaryStageBaseJointWeight
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
import all JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeBaseStageJointRegularity
import all JainFirst.Pairwise.NativeBaseStageJointRegularity
public import JainFirst.Pairwise.NativeBaseStageMain
import all JainFirst.Pairwise.NativeBaseStageMain
public import JainFirst.Pairwise.NativeBaseStageManifoldAssembly
import all JainFirst.Pairwise.NativeBaseStageManifoldAssembly
import Lean

/-! Exhaustive actual-origin and explicit-public-head recursive Std3 audit. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let kindLabel : ConstantKind → String := fun kind ↦ match kind with
    | .defn => "definition"
    | .thm => "theorem"
    | .axiom => "axiom"
    | .opaque => "opaque"
    | .quot => "quotient"
    | .induct => "inductive"
    | .ctor => "constructor"
    | .recursor => "recursor"
  -- Expected kinds below are pinned from exact source declaration headers.
  -- theorem/lemma => .thm; def/abbrev => .defn; structure/inductive/class => .induct.
  let owners : Array (Name × Array (Name × ConstantKind)) := #[
    (`JainFirst.Pairwise.NativeBaseStageLocalRegularity, #[
      (`JainFirst.Pairwise.NativeBaseStage.exists_local_exactCentre_regularSection, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageProductDerivative, #[
      (`JainFirst.Pairwise.NativeBaseStage.localBaseChord, .defn),
      (`JainFirst.Pairwise.NativeBaseStage.localBaseStrip, .defn),
      (`JainFirst.Pairwise.NativeBaseStage.localBaseStrip_map, .thm),
      (`JainFirst.Pairwise.NativeBaseStage.exists_actualBase_productResidual_regular, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageComplexCoordinates, #[
      (`JainFirst.Pairwise.NativeBaseStage.baseComplexRawJet, .defn),
      (`JainFirst.Pairwise.NativeBaseStage.complexJets_eq_canonical, .thm),
      (`JainFirst.Pairwise.NativeBaseStage.complexStrip_field_real_smooth, .thm),
      (`JainFirst.Pairwise.NativeBaseStage.stripComplex_represented_iff_real, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageProductFrame, #[
      (`JainFirst.Pairwise.NativeBaseStage.baseNormalizedFrame_inverseRead, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageMapVariation, #[
      (`JainFirst.Pairwise.NativeBaseStage.baseNormalizedMap_hasMFDerivAt_variation, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageSectionRealized, #[
      (`JainFirst.Pairwise.NativeBaseStage.baseProductSectionChart, .defn),
      (`JainFirst.Pairwise.NativeBaseStage.exists_baseProductSectionChart_realized, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageRegularProduct, #[
      (`JainFirst.Pairwise.NativeBaseStage.exists_product_native_regularSection, .thm),
      (`JainFirst.Pairwise.NativeBaseStage.baseStage_nativeRegular_all_of_localPacket, .thm),
      (`JainFirst.Pairwise.NativeBaseStage.baseStageNativeRegular_of_localPacket, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseTubeRadius, #[
      (`JainFirst.Pairwise.GraphCoefficients.norm_lt_iff_vertexEndRead, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre, .defn),
      (`JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_apply, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.norm_lt_one_iff_baseTubeLocalFibre, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre, .defn),
      (`JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre_apply, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_dartFibre, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre_localFibre, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_bijOn, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseTubeGeometry, #[
      (`JainFirst.Pairwise.GraphCoefficients.baseStripTube, .defn),
      (`JainFirst.Pairwise.GraphCoefficients.baseStripTube_numbered, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseStripTube_contMDiffOn, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseStripTube_injOn, .thm),
      (`JainFirst.Pairwise.GraphCoefficients.baseStripTube_eq_assembledMap, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseNormalizedJets, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.baseClosedComplexStrip, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_apply, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_symm_apply, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFibre_mem, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTransport, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_ae, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_raw, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_raw_of_locals, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue_apply, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripComplexRaw, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedValue_raw, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSource_complexRaw_of_locals, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseTubularChart, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedRegion, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.isOpen_baseStripNormalizedRegion, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedRegion_core, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedMap, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalized_tubularChartRealization, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.exists_baseStripNormalized_tubularChartRealization, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseBoundaryTangents, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.baseLower_tangentAt_iff, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseUpper_tangentAt_iff, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStage_tangentAt_iff, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStage_support_of_local, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTarget, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTarget_ae, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_ae, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_residual, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_zero, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedDerivative, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_hasFDerivAt, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedDerivative_surjective, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_contDiffOn, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseNormalizedTrace, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_boundary, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseFrameBounds, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_bounds, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseReferenceSpectral, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStageReferenceData, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.finite_baseStageReferenceChords, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.exists_baseStageReference_endSpectral, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.exists_baseStageReference_spectralCap, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStage_endSpectral_transfer, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStage_selected_hamiltonian_eq, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStageReferenceChord, .defn),
      (`JainFirst.Pairwise.OrdinaryStageBase.baseStage_selected_chord_structure_eq, .thm),
      (`JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_spectralCap_before_localSelection, .thm)]),
    (`JainFirst.Pairwise.OrdinaryStageBaseJointWeight, #[
      (`JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_jointSelectedWeight, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageOriginalPacket, #[
      (`JainFirst.Pairwise.NativeBaseStage.OriginalLocalPacket, .defn),
      (`JainFirst.Pairwise.NativeBaseStage.originalLocalPacket_selector, .thm),
      (`JainFirst.Pairwise.NativeBaseStage.originalLocalPacket_nativeFields, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageJointRegularity, #[
      (`JainFirst.Pairwise.NativeBaseStage.selectedWeightOrder_with_nativeBase, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageMain, #[
      (`JainFirst.Pairwise.NativeBaseStage.selectedWeightOrder_with_originalPacket_nativeBase, .thm)]),
    (`JainFirst.Pairwise.NativeBaseStageManifoldAssembly, #[
      (`JainFirst.Pairwise.NativeBaseStage.hasMFDerivAt_baseAssembly, .thm)])]
  unless owners.size == 21 do
    throwError "Native base stage audit requires exactly the pinned implementation owners"
  unless owners.foldl (fun (n : Nat) entry ↦ n + entry.2.size) 0 == 84 do
    throwError "Native base stage audit requires exactly the pinned 84 API heads"
  unless owners.foldl (fun (n : Nat) entry ↦ n + (entry.2.filter (fun r ↦ r.2 == .thm)).size) 0 == 62 do
    throwError "Native base stage audit requires exactly the source-pinned 62 theorem heads"
  unless owners.foldl (fun (n : Nat) entry ↦ n + (entry.2.filter (fun r ↦ r.2 == .defn)).size) 0 == 22 do
    throwError "Native base stage audit requires exactly the source-pinned 22 definition heads"
  unless owners.foldl (fun (n : Nat) entry ↦ n + (entry.2.filter (fun r ↦ r.2 == .induct)).size) 0 == 0 do
    throwError "Native base stage audit requires exactly the source-pinned zero inductive heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if required.isEmpty then
      throwError m!"Native base stage owner has no required exported API: {owner}"
    if seenOwners.contains owner then
      throwError m!"Duplicate native base stage owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native base stage implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native base stage owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native base stage owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native base stage actual-origin inventory: {owner}"
    for (name, expectedKind) in required do
      unless expectedKind == .thm || expectedKind == .defn || expectedKind == .induct do
        throwError m!"Unsupported pinned native base stage API kind for {name}: {kindLabel expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate native base stage required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native base stage public head: {name}"
      if isPrivateName name then
        throwError m!"Native base stage required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Native base stage public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Native base stage public head has no kernel declaration: {name}"
      | some info =>
        let actualKind := ConstantKind.ofConstantInfo info
        unless actualKind == expectedKind do
          throwError m!"Wrong native base stage API kind for {name}: expected {kindLabel expectedKind}, got {kindLabel actualKind}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native base stage axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let actualKind := ConstantKind.ofConstantInfo (fullEnv.find? name).get!
      let requiredKind := (required.find? (fun requirement ↦ requirement.1 == name)).map
        (fun requirement ↦ kindLabel requirement.2)
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindLabel actualKind)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson requiredKind.isSome),
        ("required_kind", toJson requiredKind),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_BASE_STAGE_FULL_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == .thm)).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == .defn)).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == .induct)).size))]
    logInfo m!"NATIVE_BASE_STAGE_FULL_ORIGIN {summary.compress}"
  unless seenRequired.size == 84 do
    throwError "Native base stage audit must check exactly the pinned explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("required_theorems", toJson (owners.foldl (fun (n : Nat) entry ↦ n + (entry.2.filter (fun requirement ↦ requirement.2 == .thm)).size) 0)),
    ("required_definitions", toJson (owners.foldl (fun (n : Nat) entry ↦ n + (entry.2.filter (fun requirement ↦ requirement.2 == .defn)).size) 0)),
    ("required_inductives", toJson (owners.foldl (fun (n : Nat) entry ↦ n + (entry.2.filter (fun requirement ↦ requirement.2 == .induct)).size) 0)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_BASE_STAGE_FULL_SUMMARY {summary.compress}"
