module

public import JainFirst.Pairwise.NativeGraphClosedArea
public import JainFirst.Pairwise.NativeGraphStripClassArea
public import JainFirst.Pairwise.NativeGraphVertexActualArea
public import JainFirst.Pairwise.NativeVertexAreaSupport
public import JainFirst.Pairwise.StripFamilyCaps
public import JainFirst.Pairwise.StripFamilyAreaClass
public import JainFirst.Pairwise.AreaFamilyClosedRelabel
public import JainFirst.Pairwise.MixedStageFinalFrameEndCharts
public import JainFirst.Pairwise.NativeGraphFinalFrameVertexArea
public import JainFirst.Pairwise.NativeGraphFinalFrameArea
public import JainFirst.Pairwise.ClosedCharacterRelabel
public import JainFirst.Pairwise.MixedStageSelectedEnergyDegree
public import JainFirst.Pairwise.MixedStageChosenHeightEnergyDegree

import all JainFirst.Pairwise.NativeGraphClosedArea
import all JainFirst.Pairwise.NativeGraphStripClassArea
import all JainFirst.Pairwise.NativeGraphVertexActualArea
import all JainFirst.Pairwise.NativeVertexAreaSupport
import all JainFirst.Pairwise.StripFamilyCaps
import all JainFirst.Pairwise.StripFamilyAreaClass
import all JainFirst.Pairwise.AreaFamilyClosedRelabel
import all JainFirst.Pairwise.MixedStageFinalFrameEndCharts
import all JainFirst.Pairwise.NativeGraphFinalFrameVertexArea
import all JainFirst.Pairwise.NativeGraphFinalFrameArea
import all JainFirst.Pairwise.ClosedCharacterRelabel
import all JainFirst.Pairwise.MixedStageSelectedEnergyDegree
import all JainFirst.Pairwise.MixedStageChosenHeightEnergyDegree
import Lean

/-! Exhaustive actual-origin inventory of13 implementation modules, requiring
all147 explicit public heads. Every private/generated originating constant is
checked recursively against exactly propext, Classical.choice and Quot.sound.
No generated/private count is guessed. Missing/duplicate/private/wrong-origin
required APIs fail closed. UNEXECUTED supplemental audit source. -/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[
    `JainFirst.Pairwise.NativeGraphClosedArea,
    `JainFirst.Pairwise.NativeGraphStripClassArea,
    `JainFirst.Pairwise.NativeGraphVertexActualArea,
    `JainFirst.Pairwise.NativeVertexAreaSupport,
    `JainFirst.Pairwise.StripFamilyCaps,
    `JainFirst.Pairwise.StripFamilyAreaClass,
    `JainFirst.Pairwise.AreaFamilyClosedRelabel,
    `JainFirst.Pairwise.MixedStageFinalFrameEndCharts,
    `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea,
    `JainFirst.Pairwise.NativeGraphFinalFrameArea,
    `JainFirst.Pairwise.ClosedCharacterRelabel,
    `JainFirst.Pairwise.MixedStageSelectedEnergyDegree,
    `JainFirst.Pairwise.MixedStageChosenHeightEnergyDegree]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Selected physical energy implementation module was not imported: {moduleName}"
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
      throwError m!"Selected physical energy audit found no declarations in implementation module: {moduleName}"
  let required : Array (Name × Name) := #[
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphBranes_vertex_record, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphLabelModel, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphLabelSupportCharts, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphLabelSupport_isManifold, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphLabelSupport_sigmaCompactSpace, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphLabel_support_inclusion_smooth, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphLabel_support_form_zero, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphFamilyArea, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphFamilyTotalDegree, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphFamilyTotalDegree_disc, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphFamilyArea_disc, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphFamilyArea_eq_two_pi_mul_totalDegree, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphFamilyArea_sub_eq_two_pi_mul_degree_sub, `JainFirst.Pairwise.NativeGraphClosedArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphNativeStripClassArea, `JainFirst.Pairwise.NativeGraphStripClassArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphNativeStripTotalDegree, `JainFirst.Pairwise.NativeGraphStripClassArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphFamilyArea_mixedStageClosedStripDifference, `JainFirst.Pairwise.NativeGraphStripClassArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphArea.graphNativeStripClassArea_sub_eq_two_pi_mul_degree_sub, `JainFirst.Pairwise.NativeGraphStripClassArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexTrine_inclusion_smooth, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexTrine_form_zero, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexProjection_smooth, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexFactorForm, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexFactorForm_eq_dart_sum, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexFactorForm_sum, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexFactorForm_closed, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertex_projection_square, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexFactorForm_vanish, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.embedded_vertex_projection_pair_eq, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertexEmbedded_factor_area, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertexEmbeddedArea_eq_sum, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.vertexDegrees_total_eq_trine_sum, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertexRelativeArea, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertexRelativeArea_eq_two_pi_mul_sum_vertexDegrees, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertexSupportArea, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertex_support_square, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertexSupportArea_eq_nativeVertexRelativeArea, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexArea.nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees, `JainFirst.Pairwise.NativeGraphVertexActualArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexModel, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexParam_isLagrangianEmbedding, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexCarrierToSupport, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexCarrierToSupport_val, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportHomeomorph, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.vertexBraneParam_supportHomeomorph, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportCharts, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupport_isManifold, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportDiffeomorph, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportDiffeomorph_val, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.vertex_support_inclusion_smooth, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexEmbedded_form_zero, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.vertex_support_form_zero, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupport_compactSpace, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupport_sigmaCompactSpace, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexEmbeddedPair, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportMap, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportMap_fst, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportIso, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.isIso_nativeVertexSupportMap, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexSupportHomologyIso, `JainFirst.Pairwise.NativeVertexAreaSupport),
    (`JainFirst.familyStripCapsJoin_apply, `JainFirst.Pairwise.StripFamilyCaps),
    (`JainFirst.SmoothLabelledSquareFamily, `JainFirst.Pairwise.StripFamilyCaps),
    (`JainFirst.smoothLabelledSquareFamily_of_stripCaps, `JainFirst.Pairwise.StripFamilyCaps),
    (`JainFirst.labelledHomotopic_familyStripCapsJoin_compactStripSquare, `JainFirst.Pairwise.StripFamilyCaps),
    (`JainFirst.Floer.Strip.exists_capped_family_representatives, `JainFirst.Pairwise.StripFamilyCaps),
    (`JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_of_twoSmoothSides, `JainFirst.Pairwise.StripFamilyAreaClass),
    (`JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_polygonClass_eq_setIntegral, `JainFirst.Pairwise.StripFamilyAreaClass),
    (`JainFirst.Floer.nativeClassAreaFamily, `JainFirst.Pairwise.StripFamilyAreaClass),
    (`JainFirst.Floer.Strip.areaEvaluationFamily_nativeClass_eq_energy_sub_hamiltonian, `JainFirst.Pairwise.StripFamilyAreaClass),
    (`JainFirst.Unconditional.Extraction.EnergyArea.familyRestrictionClassMap, `JainFirst.Pairwise.AreaFamilyClosedRelabel),
    (`JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_restriction_disc, `JainFirst.Pairwise.AreaFamilyClosedRelabel),
    (`JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_restriction_closed, `JainFirst.Pairwise.AreaFamilyClosedRelabel),
    (`JainFirst.Floer.V4.chordFlowForward_lagrangianEmbedding, `JainFirst.Pairwise.MixedStageFinalFrameEndCharts),
    (`JainFirst.Floer.V4.chordFlowForward_tangent_isCompl, `JainFirst.Pairwise.MixedStageFinalFrameEndCharts),
    (`JainFirst.Floer.V4.chordFinalFrameStrip_sameEnds_degree_difference, `JainFirst.Pairwise.MixedStageFinalFrameEndCharts),
    (`JainFirst.Pairwise.MixedStageFinalFrameEndCharts, `JainFirst.Pairwise.MixedStageFinalFrameEndCharts),
    (`JainFirst.Pairwise.mixedStageFinalFrame_endCharts_of_nondegenerate, `JainFirst.Pairwise.MixedStageFinalFrameEndCharts),
    (`JainFirst.Pairwise.exists_mixedStageFinalFrame_selected_endCharts, `JainFirst.Pairwise.MixedStageFinalFrameEndCharts),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexFlow_smooth, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexFlowDiffeomorph, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexParam, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexParam_smooth, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexParam_isEmbedding, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexParam_isSmoothEmbedding, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexParam_range, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexCarrierToSupport, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexCarrierToSupport_val, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportHomeomorph, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexParam_supportHomeomorph, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportCharts, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupport_isManifold, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportDiffeomorph, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportDiffeomorph_val, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertex_support_inclusion_smooth, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertex_support_isSmoothEmbedding, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexParam_form_zero, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertex_support_form_zero, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupport_compactSpace, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupport_sigmaCompactSpace, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexPair, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexImageBrane, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportArea, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexReverseSupport, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexReverseSupport_smooth, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertex_reverse_square, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportArea_eq_inverse_pair_map_comp_original, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexImageBrane_evaluate, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeFinalFrameVertexArea.finalVertexSupportArea_eq_two_pi_mul_sum_imageBrane, `JainFirst.Pairwise.NativeGraphFinalFrameVertexArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabels, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabelPair, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabelModel, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabelSupportCharts, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabelSupport_isManifold, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabelSupport_sigmaCompactSpace, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabel_support_isSmoothEmbedding, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabel_support_inclusion_smooth, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameLabel_support_form_zero, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameBranes, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameBranes_vertex_evaluate, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFramePolygonDegrees, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameFamilyTotalDegree, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameFamilyArea, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFramePolygonDegrees_disc, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameFamilyTotalDegree_disc, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameFamilyArea_disc, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameFamilyArea_eq_two_pi_mul_totalDegree, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.GraphCoefficients.NativeGraphFinalFrameArea.finalFrameFamilyArea_sub_eq_two_pi_mul_degree_sub, `JainFirst.Pairwise.NativeGraphFinalFrameArea),
    (`JainFirst.Pairwise.characterRestrictionClassMap, `JainFirst.Pairwise.ClosedCharacterRelabel),
    (`JainFirst.Pairwise.evaluate_restriction_disc, `JainFirst.Pairwise.ClosedCharacterRelabel),
    (`JainFirst.Pairwise.evaluate_restriction_closed, `JainFirst.Pairwise.ClosedCharacterRelabel),
    (`JainFirst.Floer.Strip.nativeClassUnrelabel_back_polygonClass, `JainFirst.Pairwise.ClosedCharacterRelabel),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeIndex, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeLabels, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeModel, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeCharts, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNative_isManifold, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNative_sigmaCompactSpace, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNative_isSmoothEmbedding, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNative_form_zero, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeBranes, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeDegrees, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeTotalDegree, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeArea, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeArea_disc, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.selectedNativeArea_closed, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.mixedStage_energy_sub_eq_two_pi_mul_original_character, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.original_character_eq_graph_of_closed, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.mixedStage_energy_sub_eq_two_pi_mul_graphDegree, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.GraphCoefficients.SelectedEnergyDegree.mixedStage_fixedDatum_energyDegree_allStages, `JainFirst.Pairwise.MixedStageSelectedEnergyDegree),
    (`JainFirst.Pairwise.exists_nativeTraceEnds_prescribedReferences_energyDegree, `JainFirst.Pairwise.MixedStageChosenHeightEnergyDegree)]
  unless required.size == 147 do
    throwError "Selected physical energy required-public table must contain exactly 147 entries"
  let mut seenRequired : Array Name := #[]
  for (name, _) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate selected physical energy required public API: {name}"
    seenRequired := seenRequired.push name
  for (name, expectedOrigin) in required do
    unless env.contains name do
      throwError m!"Missing selected physical energy public API: {name}"
    unless (env.setExporting true).contains name do
      throwError m!"Required selected physical energy API is not exported: {name}"
    if isPrivateName name then
      throwError m!"Required selected physical energy API has a private name: {name}"
    let some idx := env.getModuleIdxFor? name |
      throwError m!"Selected physical energy public API has no defining-module origin: {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    unless origin == expectedOrigin do
      throwError m!"Selected physical energy API has an unexpected module origin: {name}; expected {expectedOrigin}, got {origin}"
    unless names.contains name do
      throwError m!"Selected physical energy public API was absent from the exhaustive implementation inventory: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some idx := env.getModuleIdxFor? name |
      throwError m!"Selected physical energy implementation declaration has no module origin: {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    unless modules.contains origin do
      throwError m!"Unexpected selected physical energy implementation origin for {name}: {origin}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in selected physical energy declaration {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson origin.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"SELECTED_PHYSICAL_ENERGY_AXIOMS {entry.compress}"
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
    logInfo m!"SELECTED_PHYSICAL_ENERGY_MODULE_SUMMARY {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson modules.size),
    ("declarations", toJson names.size),
    ("required_public_apis", toJson required.size),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  logInfo m!"SELECTED_PHYSICAL_ENERGY_SUMMARY {summary.compress}"
  logInfo m!"Selected physical energy exhaustive origin and standard-axiom audit passed for {names.size} declarations in {modules.size} modules."
