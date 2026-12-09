module

public import JainFirst.Pairwise.NativeStageCommonTorusTopology
public import JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison
public import JainFirst.Pairwise.NativeStageCommonTorusDegrees
public import JainFirst.Pairwise.ConstantDeterminantPlaneComparison
public import JainFirst.Pairwise.NativeStageCommonTorusDeterminantData
public import JainFirst.Pairwise.NativeStageCommonTorusGaussRange
public import JainFirst.Pairwise.ConstantComplexPlaneExtension
public import JainFirst.Pairwise.NativeStageCommonTorusPlaneComparison
public import JainFirst.Pairwise.MixedStageStageMaslovDegree
public import JainFirst.Pairwise.NativeVertexDoubleLift
public import JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement
public import JainFirst.Pairwise.MixedStageVertexMaslovDegree

import all JainFirst.Pairwise.NativeStageCommonTorusTopology
import all JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison
import all JainFirst.Pairwise.NativeStageCommonTorusDegrees
import all JainFirst.Pairwise.ConstantDeterminantPlaneComparison
import all JainFirst.Pairwise.NativeStageCommonTorusDeterminantData
import all JainFirst.Pairwise.NativeStageCommonTorusGaussRange
import all JainFirst.Pairwise.ConstantComplexPlaneExtension
import all JainFirst.Pairwise.NativeStageCommonTorusPlaneComparison
import all JainFirst.Pairwise.MixedStageStageMaslovDegree
import all JainFirst.Pairwise.NativeVertexDoubleLift
import all JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement
import all JainFirst.Pairwise.MixedStageVertexMaslovDegree
import Lean

/-!
SOURCE-ONLY, UNEXECUTED exhaustive actual-origin audit. All implementation
origins must be imported and nonempty. Every originating constant, including
private/generated declarations, is recursively checked against the three
standard foundations; all named public APIs must exist at their actual origin.
Per-declaration JSON and full named public types/axioms are emitted.
-/

open Lean Elab Command

#check @JainFirst.Pairwise.NativeStageCommonTorus.constantLeft
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.constantLeft

#check @JainFirst.Pairwise.NativeStageCommonTorus.constantLeft_fundamentalGroup_surjective
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.constantLeft_fundamentalGroup_surjective

#check @JainFirst.Pairwise.NativeStageCommonTorus.constantLeft_homologyOne_surjective
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.constantLeft_homologyOne_surjective

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedActivePoint
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedActivePoint

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedActivePoint_height
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedActivePoint_height

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusCarrier
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusCarrier

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonCarrierInclusion
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonCarrierInclusion

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_active_false
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_active_false

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_active_true
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_active_true

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_inactive
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_inactive

#check @JainFirst.Pairwise.NativeStageCommonTorus.continuous_commonTorusParam
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.continuous_commonTorusParam

#check @JainFirst.Pairwise.NativeStageCommonTorus.injective_commonTorusParam
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.injective_commonTorusParam

#check @JainFirst.Pairwise.NativeStageCommonTorus.isEmbedding_commonTorusParam
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.isEmbedding_commonTorusParam

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_stage
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_stage

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_clifford
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_clifford

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_empty
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_empty

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusPair
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusPair

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToClifford
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToClifford

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_fst
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_fst

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage_fst
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage_fst

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToClifford_fst
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToClifford_fst

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageCarrierToSupport
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageCarrierToSupport

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageCarrierToSupport_val
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageCarrierToSupport_val

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_snd_eq
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_snd_eq

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_homologyOne_surjective
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_homologyOne_surjective

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_relative_surjective
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_relative_surjective

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePair
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePair

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeProjection
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeProjection

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeAbsoluteDegree
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeAbsoluteDegree

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalMap
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalMap

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_component_height
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_component_height

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleMap
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleMap

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree_absolute
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree_absolute

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree_absolute
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree_absolute

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_relative_lifts
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_relative_lifts

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_two_diagonalDegree_eq_four_poleDegrees
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_two_diagonalDegree_eq_four_poleDegrees

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToFixedEdge
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToFixedEdge

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_diagonal_factor
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_diagonal_factor

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage_pole_factor
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage_pole_factor

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_inactive_pole_eq_emptyStage
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_inactive_pole_eq_emptyStage

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_stageDiagonalDegree_eq_fixedEdgeDegree
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_stageDiagonalDegree_eq_fixedEdgeDegree

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_inactivePoleDegree_eq_emptyStage
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_inactivePoleDegree_eq_emptyStage

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_activeDegree_eq_emptyStageDegree
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_activeDegree_eq_emptyStageDegree

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_stageDegrees_eq_emptyStageDegrees
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_stageDegrees_eq_emptyStageDegrees

#check @JainFirst.complexLineSectionWinding_pair_eq_of_constantPlaneMap
#print axioms JainFirst.complexLineSectionWinding_pair_eq_of_constantPlaneMap

#check @JainFirst.Pairwise.NativeStageCommonTorus.sphereProductComplexRealReference_eq_roundReference
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.sphereProductComplexRealReference_eq_roundReference

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPoint
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPoint

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusParam
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusParam

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusParam_embedding
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusParam_embedding

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane_isRealForm
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane_isRealForm

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePoint
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePoint

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane_isRealForm
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane_isRealForm

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap_proj
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap_proj

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap_proj
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap_proj

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap_ray
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap_ray

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap_ray
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap_ray

#check @JainFirst.Pairwise.NativeStageCommonTorus.StageActiveDart
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.StageActiveDart

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageComplexSplit
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageComplexSplit

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageComplexSplit_apply
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageComplexSplit_apply

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageScalarComplexCoordinate
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageScalarComplexCoordinate

#check @JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageScalarComplexCoordinate
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageScalarComplexCoordinate

#check @JainFirst.Pairwise.NativeStageCommonTorus.potentialSphereCoordinates_eq_stageScalarComplexCoordinate
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.potentialSphereCoordinates_eq_stageScalarComplexCoordinate

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageActiveComplexCoordinate
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageActiveComplexCoordinate

#check @JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageActiveComplexCoordinate
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageActiveComplexCoordinate

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageInactiveComplexCoordinate
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageInactiveComplexCoordinate

#check @JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageInactiveComplexCoordinate
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageInactiveComplexCoordinate

#check @JainFirst.Pairwise.NativeStageCommonTorus.stageInactiveComplexDerivative
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.stageInactiveComplexDerivative

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedStageActiveComplexDerivative
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedStageActiveComplexDerivative

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedStageActiveComplexPlane
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedStageActiveComplexPlane

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonInactiveComplexPlane
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonInactiveComplexPlane

#check @JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap

#check @JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_mfderiv_active
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_mfderiv_active

#check @JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_mfderiv_inactive
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_mfderiv_inactive

#check @JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_range_map_stageComplexSplit
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_range_map_stageComplexSplit

#check @JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusBasePoint
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusBasePoint

#check @JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam_inactive
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam_inactive

#check @JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam_active
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam_active

#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedTorusActiveComplexPlane
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.fixedTorusActiveComplexPlane

#check @JainFirst.Pairwise.NativeStageCommonTorus.nativeTorusComplexMap
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.nativeTorusComplexMap

#check @JainFirst.Pairwise.NativeStageCommonTorus.nativeTorusComplexMap_mfderiv_component
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.nativeTorusComplexMap_mfderiv_component

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane_map_stageComplexSplit
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane_map_stageComplexSplit

#check @JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane_map_stageComplexSplit
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane_map_stageComplexSplit

#check @JainFirst.Pairwise.isComplexRealForm_fst_of_prod
#print axioms JainFirst.Pairwise.isComplexRealForm_fst_of_prod

#check @JainFirst.Pairwise.isComplexRealForm_map_complexEquiv
#print axioms JainFirst.Pairwise.isComplexRealForm_map_complexEquiv

#check @JainFirst.Pairwise.exists_constant_complex_map_of_fixed_factors
#print axioms JainFirst.Pairwise.exists_constant_complex_map_of_fixed_factors

#check @JainFirst.Pairwise.NativeStageCommonTorus.exists_commonTorus_constant_complex_plane_map_with_inactive
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.exists_commonTorus_constant_complex_plane_map_with_inactive

#check @JainFirst.Pairwise.NativeStageCommonTorus.exists_commonTorus_constant_complex_plane_map
#print axioms JainFirst.Pairwise.NativeStageCommonTorus.exists_commonTorus_constant_complex_plane_map

#check @JainFirst.Pairwise.commonTorusStageWinding_eq_originalTorusWinding
#print axioms JainFirst.Pairwise.commonTorusStageWinding_eq_originalTorusWinding

#check @JainFirst.Pairwise.mixedStageDiscMaslov_some_eq_two_sum_stageDegrees
#print axioms JainFirst.Pairwise.mixedStageDiscMaslov_some_eq_two_sum_stageDegrees

#check @JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrine_fundamentalGroup_mul_self
#print axioms JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrine_fundamentalGroup_mul_self

#check @JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrineProduct_fundamentalGroup_mul_self
#print axioms JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrineProduct_fundamentalGroup_mul_self

#check @JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrineProduct_homologyOne_two_nsmul_zero
#print axioms JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrineProduct_homologyOne_two_nsmul_zero

#check @JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertex_homologyOne_two_nsmul_zero
#print axioms JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertex_homologyOne_two_nsmul_zero

#check @JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertex_relative_double_lifts
#print axioms JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertex_relative_double_lifts

#check @JainFirst.complexLineSectionWinding_absolute_agreement
#print axioms JainFirst.complexLineSectionWinding_absolute_agreement

#check @JainFirst.Pairwise.actualTorusWinding_absolute_eq_graphDegrees
#print axioms JainFirst.Pairwise.actualTorusWinding_absolute_eq_graphDegrees

#check @JainFirst.Pairwise.mixedStageVertexMaslov_absolute_eq_actualTorusWinding
#print axioms JainFirst.Pairwise.mixedStageVertexMaslov_absolute_eq_actualTorusWinding

#check @JainFirst.Pairwise.mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees
#print axioms JainFirst.Pairwise.mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees

run_cmd do
  let env := (← getEnv).setExporting false
  let origins : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeStageCommonTorusTopology, #[
      `JainFirst.Pairwise.NativeStageCommonTorus.constantLeft,
      `JainFirst.Pairwise.NativeStageCommonTorus.constantLeft_fundamentalGroup_surjective,
      `JainFirst.Pairwise.NativeStageCommonTorus.constantLeft_homologyOne_surjective,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedActivePoint,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedActivePoint_height,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusCarrier,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonCarrierInclusion,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_active_false,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_active_true,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_inactive,
      `JainFirst.Pairwise.NativeStageCommonTorus.continuous_commonTorusParam,
      `JainFirst.Pairwise.NativeStageCommonTorus.injective_commonTorusParam,
      `JainFirst.Pairwise.NativeStageCommonTorus.isEmbedding_commonTorusParam,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_stage,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_clifford,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusParam_mem_empty,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusPair,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToClifford,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_fst,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage_fst,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToClifford_fst,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageCarrierToSupport,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageCarrierToSupport_val,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_snd_eq,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_homologyOne_surjective,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_relative_surjective]),
    (`JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison, #[
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePair,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeProjection,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeAbsoluteDegree,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalMap,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_component_height,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleMap,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree_absolute,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree_absolute,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_relative_lifts,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_two_diagonalDegree_eq_four_poleDegrees]),
    (`JainFirst.Pairwise.NativeStageCommonTorusDegrees, #[
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToFixedEdge,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_diagonal_factor,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToEmptyStage_pole_factor,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusToStage_inactive_pole_eq_emptyStage,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_stageDiagonalDegree_eq_fixedEdgeDegree,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_inactivePoleDegree_eq_emptyStage,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_activeDegree_eq_emptyStageDegree,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorus_stageDegrees_eq_emptyStageDegrees]),
    (`JainFirst.Pairwise.ConstantDeterminantPlaneComparison, #[
      `JainFirst.complexLineSectionWinding_pair_eq_of_constantPlaneMap]),
    (`JainFirst.Pairwise.NativeStageCommonTorusDeterminantData, #[
      `JainFirst.Pairwise.NativeStageCommonTorus.sphereProductComplexRealReference_eq_roundReference,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPoint,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusParam,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusParam_embedding,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane_isRealForm,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePoint,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane_isRealForm,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap_proj,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap_proj,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStageDeterminantPairMap_ray,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusDeterminantPairMap_ray]),
    (`JainFirst.Pairwise.NativeStageCommonTorusGaussRange, #[
      `JainFirst.Pairwise.NativeStageCommonTorus.StageActiveDart,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageComplexSplit,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageComplexSplit_apply,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageScalarComplexCoordinate,
      `JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageScalarComplexCoordinate,
      `JainFirst.Pairwise.NativeStageCommonTorus.potentialSphereCoordinates_eq_stageScalarComplexCoordinate,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageActiveComplexCoordinate,
      `JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageActiveComplexCoordinate,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageInactiveComplexCoordinate,
      `JainFirst.Pairwise.NativeStageCommonTorus.contMDiff_stageInactiveComplexCoordinate,
      `JainFirst.Pairwise.NativeStageCommonTorus.stageInactiveComplexDerivative,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedStageActiveComplexDerivative,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedStageActiveComplexPlane,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonInactiveComplexPlane,
      `JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap,
      `JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_mfderiv_active,
      `JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_mfderiv_inactive,
      `JainFirst.Pairwise.NativeStageCommonTorus.nativeStageComplexMap_range_map_stageComplexSplit,
      `JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusBasePoint,
      `JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam_inactive,
      `JainFirst.Pairwise.NativeStageCommonTorus.originalTorusCircleParam_active,
      `JainFirst.Pairwise.NativeStageCommonTorus.fixedTorusActiveComplexPlane,
      `JainFirst.Pairwise.NativeStageCommonTorus.nativeTorusComplexMap,
      `JainFirst.Pairwise.NativeStageCommonTorus.nativeTorusComplexMap_mfderiv_component,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusStagePlane_map_stageComplexSplit,
      `JainFirst.Pairwise.NativeStageCommonTorus.commonTorusOriginalTorusPlane_map_stageComplexSplit]),
    (`JainFirst.Pairwise.ConstantComplexPlaneExtension, #[
      `JainFirst.Pairwise.isComplexRealForm_fst_of_prod,
      `JainFirst.Pairwise.isComplexRealForm_map_complexEquiv,
      `JainFirst.Pairwise.exists_constant_complex_map_of_fixed_factors]),
    (`JainFirst.Pairwise.NativeStageCommonTorusPlaneComparison, #[
      `JainFirst.Pairwise.NativeStageCommonTorus.exists_commonTorus_constant_complex_plane_map_with_inactive,
      `JainFirst.Pairwise.NativeStageCommonTorus.exists_commonTorus_constant_complex_plane_map]),
    (`JainFirst.Pairwise.MixedStageStageMaslovDegree, #[
      `JainFirst.Pairwise.commonTorusStageWinding_eq_originalTorusWinding,
      `JainFirst.Pairwise.mixedStageDiscMaslov_some_eq_two_sum_stageDegrees]),
    (`JainFirst.Pairwise.NativeVertexDoubleLift, #[
      `JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrine_fundamentalGroup_mul_self,
      `JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrineProduct_fundamentalGroup_mul_self,
      `JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeTrineProduct_homologyOne_two_nsmul_zero,
      `JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertex_homologyOne_two_nsmul_zero,
      `JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertex_relative_double_lifts]),
    (`JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement, #[
      `JainFirst.complexLineSectionWinding_absolute_agreement]),
    (`JainFirst.Pairwise.MixedStageVertexMaslovDegree, #[
      `JainFirst.Pairwise.actualTorusWinding_absolute_eq_graphDegrees,
      `JainFirst.Pairwise.mixedStageVertexMaslov_absolute_eq_actualTorusWinding,
      `JainFirst.Pairwise.mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees])
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut requiredTotal := 0
  for row in origins do
    let moduleName := row.1
    let required := row.2
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native numerical implementation origin was not imported: {moduleName}"
    let names := env.constants.fold (init := #[]) fun acc name _ ↦
      match env.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
    if names.isEmpty then
      throwError m!"Native numerical audit found no originating declarations: {moduleName}"
    for name in required do
      unless env.contains name do
        throwError m!"Missing required actual numerical public API: {name}"
      unless (env.setExporting true).contains name do
        throwError m!"Required actual numerical API is not exported: {name}"
      if isPrivateName name then
        throwError m!"Required actual numerical API is private: {name}"
      unless names.contains name do
        throwError m!"Required actual numerical API has the wrong module origin: {name}"
    for name in names do
      let some idx := env.getModuleIdxFor? name |
        throwError m!"Native numerical declaration has no actual module origin: {name}"
      let origin := env.header.moduleNames[idx.toNat]!
      unless origin == moduleName do
        throwError m!"Native numerical declaration origin mismatch for {name}: {origin}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
      let entry := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson origin.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_NUMERICAL_MASLOV_DEGREE_AXIOMS {entry.compress}"
    total := total + names.size
    requiredTotal := requiredTotal + required.size
    logInfo m!"Native numerical origin {moduleName}: {names.size} declarations; {required.size} required public APIs."
  unless requiredTotal == 109 do
    throwError m!"Actual vertex required-public inventory mismatch: {requiredTotal}"
  logInfo m!"Native numerical exhaustive actual-origin audit passed for {total} declarations in {origins.size} origins; {requiredTotal} required public APIs."
