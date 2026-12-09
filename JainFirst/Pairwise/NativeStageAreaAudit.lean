module

import all JainFirst.Native.RelativeAreaFiniteSum
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Pairwise.NativeStageClosedArea
import all JainFirst.Pairwise.NativeStageDegreeArea
import all JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction
import Lean

/-!
# Exhaustive origin and standard-axiom audit for actual native stage area

Every environment constant whose actual defining module is one of these six
modules is inventoried, including private helpers, equation lemmas and other
generated constants. Every inventoried declaration is checked using the full
recursive `collectAxioms` result. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed. Missing modules, empty module inventories, missing
required public APIs, wrong API origins and private required APIs are errors.

The required-origin table includes all 82 explicit public declarations in the
implementation input manifest. Generated and private inventories are not estimated.
-/

open Lean Elab Command

#check @JainFirst.Native.Slice.Block.relativeArea_fintype_sum
#check @JainFirst.Pairwise.GraphCoefficients.stageFactorwiseArea_eq_two_pi_mul_sum_stageDegrees
#check @JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportIso
#check @JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_disc
#check @JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees
#check @JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyArea_eq_two_pi_mul_totalDegree
#check @JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyArea_sub_eq_two_pi_mul_degree_sub

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.RelativeAreaFiniteSum,
    `JainFirst.Pairwise.NativeStageActualArea,
    `JainFirst.Pairwise.NativeStageAreaSupport,
    `JainFirst.Pairwise.NativeStageClosedArea,
    `JainFirst.Pairwise.NativeStageDegreeArea,
    `JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native stage area implementation module was not imported: {moduleName}"
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    let moduleNames := names.filter fun name ↦
      match env.getModuleIdxFor? name with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]! == moduleName
    if moduleNames.isEmpty then
      throwError m!"Native stage area audit found no declarations in implementation module: {moduleName}"
  let required : Array (Name × Name) := #[
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageAntidiagonal_smooth, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEquatorBraneParam_apply, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEquatorRoundPair, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEquatorRoundPairIso, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEquatorRoundPairIso_hom_fst, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEquator_form_zero, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEquatorArea_restriction, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageEquatorCoordinate_mapsTo, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageSphereEquator_mem_of_coordinates, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Native.Slice.Block.relativeArea_finset_sum_closed, `JainFirst.Native.RelativeAreaFiniteSum),
    (`JainFirst.Native.Slice.Block.relativeArea_finset_sum_vanish, `JainFirst.Native.RelativeAreaFiniteSum),
    (`JainFirst.Native.Slice.Block.relativeArea_zero_form, `JainFirst.Native.RelativeAreaFiniteSum),
    (`JainFirst.Native.Slice.Block.relativeArea_finset_sum, `JainFirst.Native.RelativeAreaFiniteSum),
    (`JainFirst.Native.Slice.Block.relativeArea_fintype_sum, `JainFirst.Native.RelativeAreaFiniteSum),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageReadEdge, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageReadEdge_smooth, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageDartForm, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEdgeForm, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEdgeForm_eq_dart_sum, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEdgeForm_sum, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageDartForm_closed, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEdgeForm_closed, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageActiveRead, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageActiveRead_smooth, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stage_active_square, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageCircleRead, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageCircleRead_smooth, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stage_circle_square, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageDartForm_vanish, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.stageEdgeForm_vanish, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.embedded_active_pair_eq, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.embedded_circle_pair_eq, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageEmbedded_edge_area_active, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageEmbedded_dart_area, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageEmbeddedArea_eq_factorwise, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageRelativeArea, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageRelativeArea_eq_two_pi_mul_sum_stageDegrees, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageSupportArea, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStage_support_square, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageSupportArea_eq_nativeStageRelativeArea, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees, `JainFirst.Pairwise.NativeStageActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageCarrierToSupport, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageCarrierToSupport_val, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportHomeomorph, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageParam_supportHomeomorph, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupport_isManifold, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportDiffeomorph, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportDiffeomorph_val, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.support_inclusion_smooth, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageEmbedded_form_zero, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.support_form_zero, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupport_compactSpace, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupport_sigmaCompactSpace, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageEmbeddedPair, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportMap, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportMap_fst, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportIso, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.isIso_nativeStageSupportMap, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportHomologyIso, `JainFirst.Pairwise.NativeStageAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageLabels, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyArea, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyDegrees, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyTotalDegree, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyDegrees_disc, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyTotalDegree_disc, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyArea_disc, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyArea_eq_two_pi_mul_totalDegree, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageArea.compactStageFamilyArea_sub_eq_two_pi_mul_degree_sub, `JainFirst.Pairwise.NativeStageClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageAntidiagonalPairMap, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageAntidiagonalPairMap_comp_offDiagonal, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageAntidiagonalDegree_eq_stageDiagonalDegree, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageEquatorPairMap, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageEquatorPairMap_comp_hemisphere, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageEquatorDegree_eq_stagePoleDegree, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageFactorArea, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageFactorArea_eq_two_pi_mul_stageDegrees, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageFactorwiseArea, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Pairwise.GraphCoefficients.stageFactorwiseArea_eq_two_pi_mul_sum_stageDegrees, `JainFirst.Pairwise.NativeStageDegreeArea),
    (`JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_of_smoothSide, `JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction),
    (`JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_disc, `JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction),
    (`JainFirst.Pairwise.GraphCoefficients.NativeStageSupport.nativeStageSupportCharts, `JainFirst.Pairwise.NativeStageAreaSupport)]
  for (name, expectedOrigin) in required do
    unless env.contains name do
      throwError m!"Missing native stage area public API: {name}"
    if isPrivateName name then
      throwError m!"Required native stage area API has a private name: {name}"
    let some idx := env.getModuleIdxFor? name |
      throwError m!"Native stage area public API has no defining-module origin: {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    unless origin == expectedOrigin do
      throwError m!"Native stage area API has an unexpected module origin: {name}; expected {expectedOrigin}, got {origin}"
    unless names.contains name do
      throwError m!"Native stage area public API was absent from the exhaustive implementation inventory: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some idx := env.getModuleIdxFor? name |
      throwError m!"Native stage area implementation declaration has no module origin: {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    unless modules.contains origin do
      throwError m!"Unexpected native stage area implementation origin for {name}: {origin}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in native stage area declaration {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson origin.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"NATIVE_STAGE_AREA_AXIOMS {entry.compress}"
  for moduleName in modules do
    let moduleNames := names.filter fun name ↦
      match env.getModuleIdxFor? name with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]! == moduleName
    let privateCount := (moduleNames.filter isPrivateName).size
    let publicCount := moduleNames.size - privateCount
    let requiredCount := (required.filter fun entry ↦ entry.2 == moduleName).size
    let summary := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("declarations", toJson moduleNames.size),
      ("private", toJson privateCount),
      ("nonprivate", toJson publicCount),
      ("required_public_apis", toJson requiredCount)]
    logInfo m!"NATIVE_STAGE_AREA_MODULE_SUMMARY {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson modules.size),
    ("declarations", toJson names.size),
    ("required_public_apis", toJson required.size),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  logInfo m!"NATIVE_STAGE_AREA_SUMMARY {summary.compress}"
  logInfo m!"Native stage area exhaustive origin and standard-axiom audit passed for {names.size} declarations in {modules.size} modules."
