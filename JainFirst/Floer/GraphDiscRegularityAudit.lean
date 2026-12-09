module

public import JainFirst.Floer.GraphActiveDiscRegularity
public import JainFirst.Floer.GraphActiveDiscSliceNormalization
public import JainFirst.Floer.GraphActiveDiscSlicedSection
public import JainFirst.Floer.GraphCliffordDiscRegularity
public import JainFirst.Floer.GraphCliffordDiscSlicedRegularity
public import JainFirst.Floer.GraphConstantDiscCoordinates
public import JainFirst.Floer.GraphConstantDiscFredholm
public import JainFirst.Floer.GraphConstantDiscLinearization
public import JainFirst.Floer.GraphConstantDiscRegularSection
public import JainFirst.Floer.GraphConstantRoundRegularity
public import JainFirst.Floer.GraphDiscActiveFactor
public import JainFirst.Floer.GraphDiscBraneDimensions
public import JainFirst.Floer.GraphDiscNativeRegularity
public import JainFirst.Floer.GraphDiscPiMarkedChart
public import JainFirst.Floer.GraphDiscPiRegularSection
public import JainFirst.Floer.GraphDiscPiRegularity
public import JainFirst.Floer.GraphDiscPiSlicedRegularity
public import JainFirst.Floer.GraphDiscPiSlicedSection
public import JainFirst.Floer.GraphDiscProductRegularity
public import JainFirst.Floer.GraphDiscProductSlicedSection
public import JainFirst.Floer.GraphDiscRegroupRegularity
public import JainFirst.Floer.GraphDiscRegroupSlicedSection
public import JainFirst.Floer.GraphDiscRightSliceNormalization
public import JainFirst.Floer.GraphDiscSectionRegularity
public import JainFirst.Floer.GraphDiscSliceNormalization
public import JainFirst.Floer.GraphDiscSlicedRegularSection
public import JainFirst.Floer.GraphStageDiscRegularity
public import JainFirst.Floer.GraphStageDiscSlicedRegularity
public import JainFirst.Floer.GraphVertexDiscRegularity
public import JainFirst.Floer.GraphVertexDiscSlicedRegularity
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphCliffordDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSlicedRegularity
import all JainFirst.Floer.GraphConstantDiscCoordinates
import all JainFirst.Floer.GraphConstantDiscFredholm
import all JainFirst.Floer.GraphConstantDiscLinearization
import all JainFirst.Floer.GraphConstantDiscRegularSection
import all JainFirst.Floer.GraphConstantRoundRegularity
import all JainFirst.Floer.GraphDiscActiveFactor
import all JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.Floer.GraphDiscNativeRegularity
import all JainFirst.Floer.GraphDiscPiMarkedChart
import all JainFirst.Floer.GraphDiscPiRegularSection
import all JainFirst.Floer.GraphDiscPiRegularity
import all JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.GraphDiscPiSlicedSection
import all JainFirst.Floer.GraphDiscProductRegularity
import all JainFirst.Floer.GraphDiscProductSlicedSection
import all JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphDiscRegroupSlicedSection
import all JainFirst.Floer.GraphDiscRightSliceNormalization
import all JainFirst.Floer.GraphDiscSectionRegularity
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.GraphDiscSlicedRegularSection
import all JainFirst.Floer.GraphStageDiscRegularity
import all JainFirst.Floer.GraphStageDiscSlicedRegularity
import all JainFirst.Floer.GraphVertexDiscRegularity
import all JainFirst.Floer.GraphVertexDiscSlicedRegularity
import Lean

/-!
# Exhaustive audit of the actual graph-disc regularity constructions

Every declaration originating in each listed implementation module is
checked recursively, including private auxiliary declarations. The
explicit public contract checks bind the physical section constructors,
original native full-fibre consumers, actual derivatives, index formulas,
and retained source normalizations to their true implementation owners.
Only propext, Classical.choice and Quot.sound are allowed as axioms.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphActiveDiscRegularity, #[
      `JainFirst.NativeInterface.V2.graphCliffordFactorLinearization,
      `JainFirst.NativeInterface.V2.graphCliffordFactorRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineDiscRegularSection]),
    (`JainFirst.Floer.GraphActiveDiscSliceNormalization, #[
      `JainFirst.NativeInterface.V2.graphActiveTrineDiscNormalization,
      `JainFirst.NativeInterface.V2.graphActiveHemisphereScalarNormalization,
      `JainFirst.NativeInterface.V2.graphActiveHemisphereDiscNormalization,
      `JainFirst.NativeInterface.V2.graphActiveHemisphereDiscNormalization_slice]),
    (`JainFirst.Floer.GraphActiveDiscSlicedSection, #[
      `JainFirst.NativeInterface.V2.graphCliffordActiveSlicedRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphActiveTrineDiscSlicedRegularSection]),
    (`JainFirst.Floer.GraphCliffordDiscRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphCliffordDiscRegularSection]),
    (`JainFirst.Floer.GraphCliffordDiscSlicedRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphCliffordDiscSlicedRegularSection]),
    (`JainFirst.Floer.GraphConstantDiscCoordinates, #[
      `JainFirst.NativeInterface.V2.graphRealPairCoordinates,
      `JainFirst.NativeInterface.V2.graphRealPairCoordinates_re,
      `JainFirst.NativeInterface.V2.graphRealPairCoordinates_im,
      `JainFirst.NativeInterface.V2.graphRealPairCoordinates_standard,
      `JainFirst.NativeInterface.V2.graphRealPairCoordinates_real_iff,
      `JainFirst.NativeInterface.V2.graphLinearRange_horizontal_iff]),
    (`JainFirst.Floer.GraphConstantDiscFredholm, #[
      `JainFirst.NativeInterface.V2.graphDiscConstantDerivative_ae,
      `JainFirst.NativeInterface.V2.graphDiscConstantDerivative_regular]),
    (`JainFirst.Floer.GraphConstantDiscLinearization, #[
      `JainFirst.NativeInterface.V2.graphDiscConstantDerivative,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientField_zero,
      `JainFirst.NativeInterface.V2.graphDiscCoefficientResidual_hasFDerivAt_zero]),
    (`JainFirst.Floer.GraphConstantDiscRegularSection, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscRegularSection_fromChart,
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscRegularSection_of_totallyReal]),
    (`JainFirst.Floer.GraphConstantRoundRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphConstantTrineDiscRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphConstantAntidiagonalDiscRegularSection]),
    (`JainFirst.Floer.GraphDiscActiveFactor, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscPiSlicedRegularSection_of_active]),
    (`JainFirst.Floer.GraphDiscBraneDimensions, #[
      `JainFirst.NativeInterface.V2.graphDiscVertexBrane_dimension,
      `JainFirst.NativeInterface.V2.graphDiscVertexBrane_dimension_darts,
      `JainFirst.NativeInterface.V2.graphDiscStageBrane_dimension,
      `JainFirst.NativeInterface.V2.graphDiscStageBrane_dimension_darts]),
    (`JainFirst.Floer.GraphDiscNativeRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreRegularSection_intrinsic,
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreRegularSection_intrinsic]),
    (`JainFirst.Floer.GraphDiscPiMarkedChart, #[
      `JainFirst.NativeInterface.V2.graphDiscPiSlice,
      `JainFirst.NativeInterface.V2.graphDiscPiSlice_apply,
      `JainFirst.NativeInterface.V2.graphDiscPiSeparate,
      `JainFirst.NativeInterface.V2.graphDiscPiActiveDomainEquiv,
      `JainFirst.NativeInterface.V2.graphDiscPiSliceEquiv,
      `JainFirst.NativeInterface.V2.graphDiscPiSliceEquiv_val,
      `JainFirst.NativeInterface.V2.graphDiscPiResidual_eq_zero,
      `JainFirst.NativeInterface.V2.graphDiscPiSlicedZeroHomeomorph,
      `JainFirst.NativeInterface.V2.graphDiscPiSlicedZeroHomeomorph_val]),
    (`JainFirst.Floer.GraphDiscPiRegularSection, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscPiRegularSection]),
    (`JainFirst.Floer.GraphDiscPiRegularity, #[
      `JainFirst.NativeInterface.V2.graphDiscPiMapKernelEquiv,
      `JainFirst.NativeInterface.V2.graphDiscPiMap_surjective,
      `JainFirst.NativeInterface.V2.graphDiscPiMap_regular,
      `JainFirst.NativeInterface.V2.graphDiscPiDerivative,
      `JainFirst.NativeInterface.V2.graphDiscPiResidual_hasFDerivAt,
      `JainFirst.NativeInterface.V2.graphDiscPiDerivative_regular]),
    (`JainFirst.Floer.GraphDiscPiSlicedRegularity, #[
      `JainFirst.NativeInterface.V2.graphDiscPiMapNormalization,
      `JainFirst.NativeInterface.V2.graphDiscPiNormalization,
      `JainFirst.NativeInterface.V2.graphDiscPiNormalization_slice,
      `JainFirst.NativeInterface.V2.graphDiscPiDerivative_normalized_regular,
      `JainFirst.NativeInterface.V2.graphDiscProdMapNormalization,
      `JainFirst.NativeInterface.V2.graphDiscProductNormalization]),
    (`JainFirst.Floer.GraphDiscPiSlicedSection, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscPiSlicedRegularSection]),
    (`JainFirst.Floer.GraphDiscProductRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscProductRegularSection]),
    (`JainFirst.Floer.GraphDiscProductSlicedSection, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscProductSlicedRegularSection]),
    (`JainFirst.Floer.GraphDiscRegroupRegularity, #[
      `JainFirst.NativeInterface.V2.graphDiscTargetEquiv,
      `JainFirst.NativeInterface.V2.exists_graphDiscRegroupRegularSection]),
    (`JainFirst.Floer.GraphDiscRegroupSlicedSection, #[
      `JainFirst.NativeInterface.V2.exists_graphDiscRegroupSlicedRegularSection]),
    (`JainFirst.Floer.GraphDiscRightSliceNormalization, #[
      `JainFirst.NativeInterface.V2.graphDiscProdMapRightNormalization,
      `JainFirst.NativeInterface.V2.graphDiscProductRightNormalization]),
    (`JainFirst.Floer.GraphDiscSectionRegularity, #[
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection,
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection.fderiv_zero,
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection.toGraphDiscSection,
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection.linearization,
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection.hasFDerivAt_zero,
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection.fredholm,
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection.surjective,
      `JainFirst.NativeInterface.V2.GraphDiscRegularSection.index_eq]),
    (`JainFirst.Floer.GraphDiscSliceNormalization, #[
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.slice_surjective,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.recovery,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.sliced_fredholm,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.sliced_index,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.sliced_surjective,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.sliced_regular,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.residual_hasFDerivAt,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.conjugate,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.slice,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.orbit₀,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.orbit₁,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.kernel₀,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.kernel₁,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.slice₀,
      `JainFirst.NativeInterface.V2.GraphDiscSliceNormalization.slice₁]),
    (`JainFirst.Floer.GraphDiscSlicedRegularSection, #[
      `JainFirst.NativeInterface.V2.GraphDiscSlicedRegularSection,
      `JainFirst.NativeInterface.V2.GraphDiscSlicedRegularSection.sliced_regular,
      `JainFirst.NativeInterface.V2.GraphDiscSlicedRegularSection.sliced_residual_hasFDerivAt,
      `JainFirst.NativeInterface.V2.GraphDiscSlicedRegularSection.toGraphDiscRegularSection,
      `JainFirst.NativeInterface.V2.GraphDiscSlicedRegularSection.normalization]),
    (`JainFirst.Floer.GraphStageDiscRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphStageEquatorPairRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphStageDiscRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreRegularSection]),
    (`JainFirst.Floer.GraphStageDiscSlicedRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphStageActivePairSlicedSection,
      `JainFirst.NativeInterface.V2.exists_graphStageDiscSlicedRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreSlicedRegularSection]),
    (`JainFirst.Floer.GraphVertexDiscRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphVertexDiscRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreRegularSection]),
    (`JainFirst.Floer.GraphVertexDiscSlicedRegularity, #[
      `JainFirst.NativeInterface.V2.exists_graphVertexDiscSlicedRegularSection,
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreSlicedRegularSection])]
  unless owners.size == 30 do
    throwError "Graph disc regularity audit must have exactly 30 implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph disc regularity owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph disc regularity implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph disc regularity owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph disc regularity owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph disc regularity actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph disc regularity required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph disc regularity public head: {name}"
      if isPrivateName name then
        throwError m!"Graph disc regularity required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph disc regularity public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph disc regularity axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_DISC_REGULARITY_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_DISC_REGULARITY_ORIGIN {summary.compress}"
  unless seenRequired.size == 102 do
    throwError "Graph disc regularity audit has the wrong explicit public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_DISC_REGULARITY_SUMMARY {summary.compress}"
