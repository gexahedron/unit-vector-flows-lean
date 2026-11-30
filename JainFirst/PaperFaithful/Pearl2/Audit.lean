module

public import JainFirst.PaperFaithful.Pearl2.Antidiagonal
public import JainFirst.PaperFaithful.Pearl2.Assembly
public import JainFirst.PaperFaithful.Pearl2.ClassicalProducts
public import JainFirst.PaperFaithful.Pearl2.CliffordAssembly
public import JainFirst.PaperFaithful.Pearl2.CliffordCanonical
public import JainFirst.PaperFaithful.Pearl2.CliffordCircle
public import JainFirst.PaperFaithful.Pearl2.CliffordClassSupport
public import JainFirst.PaperFaithful.Pearl2.CliffordIncidence
public import JainFirst.PaperFaithful.Pearl2.CliffordIndices
public import JainFirst.PaperFaithful.Pearl2.CliffordMarked
public import JainFirst.PaperFaithful.Pearl2.CliffordMorse
public import JainFirst.PaperFaithful.Pearl2.CliffordMorseGenerators
public import JainFirst.PaperFaithful.Pearl2.CliffordMorseProducts
public import JainFirst.PaperFaithful.Pearl2.CliffordProductMarked
public import JainFirst.PaperFaithful.Pearl2.CliffordRoundLocal
public import JainFirst.PaperFaithful.Pearl2.CliffordRoundMarked
public import JainFirst.PaperFaithful.Pearl2.CliffordSupport
public import JainFirst.PaperFaithful.Pearl2.Indices
public import JainFirst.PaperFaithful.Pearl2.MorseAssembly
public import JainFirst.PaperFaithful.Pearl2.MorseCup
public import JainFirst.PaperFaithful.Pearl2.MorseCupLinear
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveMetric
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveModel
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveParity
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveRadial
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveSigns
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveSmale
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrine
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveZeroClass
public import JainFirst.PaperFaithful.Pearl2.MorseTransport
public import JainFirst.PaperFaithful.Pearl2.Nullary
public import JainFirst.PaperFaithful.Pearl2.Obstructions
public import JainFirst.PaperFaithful.Pearl2.Positivity
public import JainFirst.PaperFaithful.Pearl2.RegCupTransverse
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceTransverse
public import JainFirst.PaperFaithful.Pearl2.RegTrineParamCharts
public import JainFirst.PaperFaithful.Pearl2.RegTrineParamFrame
public import JainFirst.PaperFaithful.Pearl2.RegTrineParamModels
public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
public import JainFirst.PaperFaithful.Pearl2.RegularityHemisphere
public import JainFirst.PaperFaithful.Pearl2.RegularityHomogeneous
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
public import JainFirst.PaperFaithful.Pearl2.RegularityModels
public import JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
public import JainFirst.PaperFaithful.Pearl2.TrineMorse
public import JainFirst.PaperFaithful.Pearl2.TrineShearMorse
public import JainFirst.PaperFaithful.Pearl2.Unary
public import JainFirst.PaperFaithful.Pearl2.ZeroClass

/-!
# PSS2 complete public declaration and axiom inventory

CE01/CE03/CE04/LI02/LI04/AD03/AD04/AD08: this file prints exact signatures
and axiom dependencies. Conditional premises remain visible in the signatures.
No imported source assertion is installed as a postulate.
-/

namespace JainFirst.PaperFaithful.Pearl2

#check @antidiagonalMaslov_ne_two
#check @antidiagonalMaslovTwoEvaluationFiber_isEmpty
#check @card_antidiagonalMaslovTwoEvaluationFiber
#check @OperationFamily.trineMorseParity_of_emptyDiscs
#check @OperationFamily.trineCupAtZeroClass_of_emptyDiscs
#check @triangleAccepted_of_discComponents
#check @trineCohomologyBasis_cup
#check @trineCohomologyBasis_cup_coefficient
#check @cliffordUnaryIncidence_of_countedGeometricFibres
#check @CliffordGeometry.CircleModel
#check @CliffordGeometry.circleField
#check @CliffordGeometry.circleField_adapted
#check @CliffordGeometry.productField
#check @CliffordGeometry.productField_adapted
#check @CliffordGeometry.productField_isMorseSmale
#check @CliffordGeometry.productField_morseBoundary_zero
#check @CliffordGeometry.productField_flow_apply
#check @CliffordGeometry.productField_exists_metric
#check @CliffordGeometry.PureFlowFibre
#check @CliffordGeometry.pureFlowFibre_finite
#check @CliffordGeometry.pureFlowFibre_count_zero
#check @cliffordCircleFinrankFact
#check @cliffordCircleCharts
#check @cliffordCircleManifold
#check @cliffordComponentClass_maslov_nonneg
#check @cliffordComponentClass_eq_zero_of_maslov_zero
#check @cliffordComponentClass_zero_iff
#check @cliffordDisc_constant_of_class_zero
#check @cliffordComponentClass_maslovTwo_support
#check @cliffordHemisphereClass_maslov
#check @cliffordHemisphereClass_ne_zero
#check @cliffordHemisphereClass_injective
#check @cliffordUnary_componentClass_support
#check @cliffordCriticalPoint
#check @CliffordInputCell
#check @CliffordOutputCell
#check @CliffordHemisphereIncidence
#check @cliffordHemisphereIncidence_removal
#check @cliffordHemisphereIncidenceEquiv
#check @cliffordHemisphereIncidence_card
#check @cliffordHemisphereIncidence_finite
#check @equatorDisc_coordinate_nonneg
#check @equatorDisc_maslov_nonneg
#check @equatorDisc_class_zero_of_maslov_zero
#check @equatorDisc_two_le_maslov
#check @equatorDisc_positiveClass
#check @equatorComponents_maslov_lower_bound
#check @oneCircleUnary_length_le_one
#check @oneCircleUnary_nonempty_classification
#check @hemisphereBoundary_injective
#check @TwiceMarkedHemisphereDiscs
#check @DistinctCirclePairs
#check @twiceMarkedEvaluation
#check @TwiceMarkedReparametrization
#check @twiceMarkedReparametrization_iff_evaluation_eq
#check @twiceMarkedHemisphereSetoid
#check @TwiceMarkedHemisphereModuli
#check @TwiceMarkedHemisphereModuli.mk
#check @TwiceMarkedHemisphereModuli.mk_eq_mk_iff
#check @twiceMarkedHemisphereEvaluationEquiv
#check @twiceMarkedHemisphereEvaluationEquiv_mk
#check @twiceMarkedHemisphereFibreEquiv
#check @twiceMarkedHemisphereFibre_card
#check @exists_circleHeight_adapted
#check @circleHeight_poles_ne
#check @cliffordInputCell_iff_stable
#check @cliffordOutputCell_iff_unstable
#check @circleHeight_morseBoundary_zero
#check @CliffordFlowHemisphereIncidence
#check @cliffordFlowHemisphereIncidenceEquiv
#check @cliffordFlowHemisphereIncidence_card
#check @cliffordFlowHemisphereIncidence_finite
#check @cliffordMaslovTwoUnaryEntry
#check @cliffordMaslovTwoUnaryEntry_eq
#check @cliffordMaslovTwoUnaryEntry_zero
#check @CirclePearlTraceStep
#check @circlePearlTraceStep_height_le
#check @circlePearlTrace_height_le
#check @CliffordTraceRealization
#check @untouchedCoordinateMonotonicity_of_trace
#check @cliffordUnary_classification_of_trace
#check @CliffordMorseSpace
#check @cliffordProductHeight
#check @isMorse_cliffordProductHeight
#check @mem_criticalPoints_cliffordProductHeight_iff
#check @cliffordMorsePoint
#check @cliffordMorsePoint_critical
#check @cliffordMorsePoint_index
#check @cliffordMorseGeneratorEquiv
#check @cliffordMorseGeneratorEquiv_index
#check @cliffordMorseGeneratorsFintype
#check @cliffordMorseGenerators_card
#check @morseBoundary_product_zero
#check @exists_finProduct_morseBoundary_zero
#check @exists_cliffordProduct_morseBoundary_zero
#check @hemisphereBoundary_complement_eq
#check @HemisphereEvaluationPairs
#check @ProductTwiceMarkedDiscs
#check @productTwiceMarkedEvaluation
#check @ProductTwiceMarkedReparametrization
#check @productTwiceMarkedReparametrization_iff_evaluation_eq
#check @productTwiceMarkedSetoid
#check @ProductTwiceMarkedModuli
#check @ProductTwiceMarkedModuli.mk
#check @ProductTwiceMarkedModuli.mk_eq_mk_iff
#check @productTwiceMarkedEvaluationEquiv
#check @productTwiceMarkedEvaluationEquiv_mk
#check @productTwiceMarkedFibreEquiv
#check @productTwiceMarkedFibre_card
#check @RoundLocal.roundTorusCoordinates
#check @RoundLocal.roundTorusCoordinates_symm_val
#check @RoundLocal.roundTorusCoordinates_val
#check @RoundLocal.torusParamPoint
#check @RoundLocal.roundTorusCoordinates_param
#check @RoundLocal.roundComplexPair
#check @RoundLocal.roundPair
#check @RoundLocal.roundRelativeClass_roundtrip
#check @RoundLocal.roundHemisphereClass
#check @RoundLocal.roundHemisphereClass_complex
#check @RoundLocal.roundComplexDisc
#check @RoundLocal.roundComplexDisc_relClass
#check @RoundLocal.roundStandardDisc
#check @RoundLocal.roundStandardDisc_relClass
#check @RoundLocal.RoundTwiceMarkedDiscs
#check @RoundLocal.roundTwiceMarkedComplex
#check @RoundLocal.roundTwiceMarked_reparametrized_iff
#check @RoundLocal.RoundTwiceMarkedModuli
#check @RoundLocal.roundTwiceMarkedToComplex
#check @RoundLocal.roundTwiceMarkedComplexEquiv
#check @RoundLocal.roundTwiceMarkedComplexEquiv_evaluation
#check @RoundLocal.RoundHemisphereIncidence
#check @RoundLocal.roundHemisphereIncidenceEquiv
#check @RoundLocal.roundHemisphereIncidence_card
#check @RoundLocal.roundHemisphereIncidence_finite
#check @roundTorusCoordinates_eq
#check @roundHemisphereClass_eq
#check @RoundTwiceMarkedModuli
#check @roundTwiceMarkedComplexEquiv
#check @roundTwiceMarkedComplexEquiv_evaluation
#check @RoundHemisphereIncidence
#check @roundHemisphereIncidenceEquiv
#check @roundHemisphereIncidence_card
#check @roundHemisphereIncidence_finite
#check @cliffordComponentClass
#check @cliffordCoordinateDegree
#check @cliffordTotalDegree
#check @cliffordCoordinateDegree_nonneg
#check @cliffordCoordinateDegree_zero_boundary_eq
#check @cliffordTotalDegree_nonneg
#check @cliffordComponentClass_maslov
#check @UntouchedCoordinateMonotonicity
#check @clifford_removed_card_le_totalDegree
#check @cliffordUnary_totalDegree_le_one
#check @cliffordUnary_maslov_le_two
#check @cliffordUnary_length_le_one
#check @cliffordUnary_nonempty_classification
#check @OperationFamily.rigidIndex_of_discComponents
#check @triangleAccepted_of_projectiveSlices
#check @triangleAccepted_of_geometricLocalFibres
#check @Cup.inputField
#check @Cup.inputField_adapted
#check @Cup.inputField_exists_metric
#check @Cup.FlowNode
#check @Cup.flowNode_iff_flagCondition
#check @Cup.flowNode_iff_affineNormalMap_zero
#check @Cup.FlowFibre
#check @Cup.flowFibreEquivFlagFibre
#check @Cup.flowFibreUnique
#check @Cup.card_flowFibre
#check @OperationFamily.trineCupAtZeroClass_of_flowFibres
#check @Cup.vandermonde
#check @Cup.valueDiffeomorph
#check @Cup.reverseValues
#check @Cup.reverseValueDiffeomorph
#check @Cup.FlagCondition
#check @Cup.LinearCondition
#check @Cup.flagCondition_mk_iff
#check @Cup.polynomialCoefficients
#check @Cup.polynomialCoefficients_leading
#check @Cup.polynomialCoefficients_condition
#check @Cup.linearEquations_eq_smul
#check @Cup.linearCondition_eq_smul
#check @Cup.constraintMap
#check @Cup.constraintMap_ker
#check @Cup.constraintMap_rank
#check @Cup.flagPoint
#check @Cup.flagPoint_mem
#check @Cup.flagCondition_unique
#check @Cup.flagFibreUnique
#check @Cup.card_flagFibre
#check @projectiveReflection_fixed_of_not_mem_affineOpen
#check @projectiveFlow_not_mem_affineOpen
#check @projectiveMomentLocalChart_source_subset
#check @projectiveMomentLocalChart_coord_zero_iff
#check @affineChart_zero_iff_not_mem_affineOpen
#check @rp3_coordinateLine_critical
#check @rp3LocalChart_weight_neg_iff
#check @rp3SymmetricField_stable_not_mem_affineOpen
#check @rp3SymmetricField_stable_mem_affineOpen
#check @rp3SymmetricField_mem_stableSet_iff
#check @rp3SymmetricField_unstable_not_mem_affineOpen
#check @rp3SymmetricField_unstable_mem_affineOpen
#check @rp3SymmetricField_mem_unstableSet_iff
#check @rp3AdjacentVector
#check @rp3AdjacentVector_ne_zero
#check @rp3AdjacentPoint
#check @rp3AdjacentPoint_mem_affineOpen_iff
#check @rp3_coordinateLine_value
#check @rp3Function_adjacentPoint
#check @rp3AdjacentPoint_mem_slice
#check @rp3SymmetricField_adjacentSliceEquivBool
#check @rp3SymmetricField_adjacentSlice_finite
#check @rp3SymmetricField_adjacentSlice_card
#check @rp3SymmetricField_adjacentSlice_count_zero
#check @projectiveMomentScale
#check @sq_projectiveMomentScale
#check @projectiveMomentScale_pos
#check @projectiveMomentCoord
#check @projectiveMomentCoord_apply
#check @projectiveMomentMorseChart
#check @projectiveMomentMorseChart_toChart
#check @projectiveMomentMorseChart_source
#check @projectiveMomentMorseChart_coord
#check @projectiveMomentMorseChart_weight
#check @projectiveMomentMorseChart_toChart_smul
#check @projectiveMomentCoord_smul
#check @projectiveMomentMorseChart_euclideanForm_smul
#check @projectiveMomentChartDomain
#check @isOpen_projectiveMomentChartDomain
#check @coordinateLine_mem_projectiveMomentChartDomain
#check @projectiveMomentLocalChart
#check @exists_signs_invariant_projectiveMetric_explicitCharts
#check @exists_signs_invariant_contMDiffRiemannianMetric_projectiveMomentFunction
#check @exists_projectiveAdaptedField_explicitCharts
#check @exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul
#check @rp3LocalChart
#check @exists_rp3_reflection_adapted_normalForm
#check @exists_rp3_reflection_adapted
#check @rp3SymmetricField
#check @rp3SymmetricField_adapted
#check @rp3SymmetricField_reflection
#check @rp3SymmetricField_normalForm
#check @projectiveReflection_ne_on_slice
#check @projectiveReflection_mem_slice
#check @projectiveTrajectorySlice_pairing
#check @finite_count_zero_of_involutive
#check @projectiveTrajectorySlice_count_zero
#check @radialChart
#check @radialChart_source
#check @coe_radialChart
#check @coe_radialChart_symm
#check @radialChart_target
#check @radialChart_apply
#check @radialChart_symm_apply
#check @contDiff_radialChart
#check @contDiffOn_radialChart_symm
#check @radialChart_smul
#check @instSMulCommClassProjectiveSigns
#check @projectiveSigns_mem_affineOpen_iff
#check @projectiveSigns_coordinateLine
#check @projectiveReflection_fixed_in_affineOpen
#check @projectiveMomentFunction_signs
#check @chartSigns
#check @chartSigns_apply
#check @affineChart_signs_smul
#check @projectiveReflection
#check @projectiveReflection_apply
#check @projectiveReflection_involutive
#check @projectiveReflection_coordinateLine
#check @projective_coordinateLine_ne
#check @projectiveMomentFunction_reflection
#check @rp3SymmetricField_saddles_transverse
#check @rp3SymmetricField_morseSmale
#check @rp3SymmetricField_isMorseSmale
#check @rp3SymmetricField_morseBoundaryCoeff_zero
#check @rp3SymmetricField_morseBoundary_zero
#check @projectiveRotationHomeomorph
#check @projectiveFrameHomeomorph
#check @projectiveTrineHomeomorph
#check @projectiveRotationHomeomorph_matrix_mk
#check @contMDiff_projectiveRotationMatrix
#check @contMDiff_projectiveFrameHomeomorph
#check @contMDiff_projectiveTrineHomeomorph
#check @quaternionProjectorOfRotation
#check @quaternionProjectorOfRotation_projective
#check @contMDiff_trineRotationMatrix
#check @quaternionProjectorOfRotation_trine
#check @contMDiff_projectiveTrineHomeomorph_symm
#check @projectiveTrineDiffeomorph
#check @trineProjectiveMorseFunction
#check @trineProjective_adapted_mpullback
#check @trineMorseParity_of_projectiveSlices
#check @morseSlicePullbackEquiv
#check @morseBoundary_pullback_zero
#check @OperationFamily.nullary_index_window
#check @OperationFamily.nullary_other_isEmpty
#check @OperationFamily.nullary_class_support
#check @emptyTriangleFamily
#check @emptyTriangleFamily_finite
#check @emptyTriangleFamily_rigidIndex
#check @emptyTriangleFamily_positiveClasses
#check @emptyTriangleFamily_not_nullaryComparison
#check @triangleDisc_maslov_nonneg_and_zero_iff_constant
#check @triangleDisc_two_le_maslov
#check @triangleDisc_class_zero_iff_maslov_zero
#check @trineDiagonalDifference_ne_zero
#check @trineDiagonalDifference_maslov_zero
#check @triangleDisc_class_ne_diagonalDifference
#check @triangleDiscFamily_area_eq_pi_mul_maslov
#check @triangleDiscFamily_maslov_zero_iff_constant
#check @triangleDiscFamily_class_zero_iff_constant
#check @triangleDiscFamily_class_zero_or_maslov_pos
#check @triangleDiscFamily_maslovTwo_unique_nonconstant
#check @OperationFamily.positiveClasses_of_discComponents
#check @Cup.insertTangent
#check @Cup.NormalTarget
#check @Cup.normalLinearMap
#check @Cup.normalLinearMap_injective
#check @Cup.normalLinearMap_surjective
#check @Cup.normalLinearEquiv
#check @Cup.finrank_normalTarget
#check @Cup.affineNormalMap
#check @Cup.hasFDerivAt_affineNormalMap
#check @Cup.bijective_fderiv_affineNormalMap
#check @Cup.normalAnchorSet
#check @Cup.isOpen_normalAnchorSet
#check @Cup.flagPoint_mem_normalAnchorSet
#check @Cup.flagCondition_iff_affineNormalMap_zero
#check @Cup.flagPoint_normalTransversality
#check @Incidence.shear
#check @Incidence.shearDiffeomorph
#check @Incidence.shearDiffeomorph_coordinateLine
#check @Incidence.shearField
#check @Incidence.shearField_adapted
#check @Incidence.shearField_stable_iff
#check @Incidence.ShearStableOne
#check @Incidence.shearStableOne_iff
#check @Incidence.shearStableOne_mk_iff
#check @Incidence.axialBoundary_mem_shearStableOne_iff
#check @Incidence.axialBoundary_not_mem_canonicalStableOne
#check @Incidence.axialDisc_normalized
#check @Incidence.axialBasePoint
#check @Incidence.axialBasePoint_projective
#check @Incidence.triangleNormalizedDisc_eqOn_axial
#check @Incidence.triangleTwoMarked_secondEvaluation_eq_axial
#check @Incidence.TwoMarkedIncidenceFibre
#check @Incidence.twoMarkedIncidenceFibreUnique
#check @Incidence.card_twoMarkedIncidenceFibre
#check @Incidence.twoMarkedIncidenceEquivEvaluationFibre
#check @Incidence.twoMarkedIncidenceEquivEvaluationFibre_class
#check @Incidence.referenceBoundary
#check @Incidence.referenceBoundary_val
#check @Incidence.referenceBoundary_frame
#check @Incidence.normalizeRotation
#check @Incidence.axialDisc
#check @Incidence.axialBoundary
#check @Incidence.axialBoundary_eval
#check @Incidence.axialBoundary_one
#check @Incidence.axialBoundary_frame
#check @Incidence.axialBoundary_projector_coordinates
#check @Incidence.axialAxis
#check @Incidence.axialAxis_ne_zero
#check @Incidence.axialBoundary_antipode
#check @Incidence.axialBoundary_not_mem_affineOpen_zero_iff
#check @Incidence.axialBoundary_not_mem_affineOpen_one
#check @Incidence.axialBoundary_projector_normal_entries
#check @Incidence.normalFactor
#check @Incidence.axialBoundary_affineNormal
#check @Incidence.hasDerivAt_axialBoundary_affineNormal
#check @Incidence.axialBoundary_affineNormal_derivative_ne_zero
#check @Incidence.stableOneNormalNeighbourhood
#check @Incidence.isOpen_stableOneNormalNeighbourhood
#check @Incidence.axialBoundary_antipode_mem_normalNeighbourhood
#check @Incidence.shearStableOne_iff_affineNormal_zero
#check @Incidence.axialBoundary_stableOne_normalTransversality
#check @Parametric.trineMobiusCoordinates
#check @Parametric.TrineMobiusRegularBoundaryChart
#check @Parametric.exists_trineMobiusRegularBoundaryChart
#check @Parametric.sourceParameter
#check @Parametric.boundaryParameter
#check @Parametric.sourceMultiplier
#check @Parametric.map_rotatingLine_boundaryParameter
#check @Parametric.trineMobiusFrame
#check @Parametric.trineMobiusTangentPlanes
#check @Parametric.trineMobiusFrame_map
#check @Parametric.trineMobiusTangent_regular
#check @Parametric.triangleRotatedReference_normalized
#check @Parametric.exists_trineMobiusRepresentation
#check @Parametric.exists_trineRegularBoundaryChart_of_maslovTwo
#check @triangleClassFibreUnique
#check @triangleClassEvaluation_bijective
#check @triangleClassModuliEquiv
#check @triangleNormalized_eqOn_of_evaluation_eq
#check @triangleEvaluationFibreEquiv
#check @triangleEvaluationFibreEquiv_class
#check @triangleEvaluationCount_eq_one
#check @triangleEvaluationCycle_eq_sum
#check @triangleSweepClass_eq_boundary
#check @triangleBoundaryCycle
#check @triangleMarkedCycleComparison_boundaryCycle
#check @triangleNullaryRealization_of_enumeration
#check @triangleNullaryComparison_of_enumeration
#check @HemisphereRegularBoundaryChart
#check @exists_hemisphereRegularBoundaryChart
#check @exists_hemisphereRegularBoundaryChart_of_maslovTwo
#check @trineTangentKernel_eq_rotationOrbit
#check @trineTangentKernel_spanned_by_rotations
#check @triangleFirstMark
#check @TriangleSecondMark
#check @TriangleTwoMarkedFibre
#check @isEmpty_triangleTwoMarkedFibre_of_not_basis
#check @triangleNormalizedDisc
#check @triangleNormalizedDisc_normalized
#check @triangleNormalizedDisc_firstMark
#check @triangleNormalizedDisc_evaluation
#check @triangleTwoMarkedDisc
#check @triangleTwoMarkedOrbit
#check @triangleTwoMarkedOrbit_injective
#check @triangleTwoMarkedOrbit_surjective
#check @triangleTwoMarkedFibreEquiv
#check @triangleTwoMarkedFibreEquiv_orbit
#check @triangleTwoMarked_secondEvaluation
#check @triangleDiscBoundaryCircleMap
#check @triangleDiscBoundaryCircleMap_apply
#check @triangleDiscBoundaryCircleMap_congr
#check @triangleNormalizedDisc_boundaryCircle_unique
#check @triangleTwoMarked_secondEvaluation_eq_circle
#check @triangleSecondEvaluationLoop
#check @triangleSecondEvaluationLoop_basepoint
#check @triangleSecondEvaluationLoop_interior
#check @triangleDiscBoundaryCircleMap_pushforward
#check @triangleSecondEvaluationLoop_homology
#check @triangleSecondEvaluationCycle
#check @triangleSecondEvaluationCycle_eq_boundary
#check @triangleClasswiseSecondEvaluationCycle
#check @triangleMarkedCycleComparison_secondEvaluationCycle
#check @triangleBoundaryCycle_eq_secondEvaluationCycle
#check @TriangleRegularBoundaryChart
#check @exists_triangleRegularBoundaryChart
#check @triangleReferenceMarkedDisc
#check @triangleReferenceMarkedDisc_mark
#check @triangleReferenceMarkedDisc_apply
#check @triangleRotatedReference
#check @triangleRotatedReference_mark
#check @triangleRotatedReference_apply
#check @triangleRotatedReference_mem_productChart
#check @triangleRotatedReference_chartCoordinates
#check @triangleChartLagrangian_physicalRotation
#check @exists_triangleRotatedReference
#check @trineSymmetricField
#check @trineSymmetricField_adapted
#check @trineProjectiveMorseFunction_isMorse
#check @trineSymmetricField_isMorseSmale
#check @trineSymmetricField_morseBoundary_zero
#check @trineMorseCriticalPoint
#check @trineProjectiveMorseFunction_criticalPoints
#check @trineMorseCriticalPoint_index
#check @trineMorseSliceEquiv
#check @Incidence.shearFunction_isMorse
#check @Incidence.shearField_isMorseSmale
#check @Incidence.shearField_morseBoundary_zero
#check @Incidence.shearMorseSliceEquiv
#check @trineShearMorseFunction
#check @trineShearMorseField
#check @trineShearMorseField_adapted
#check @trineShearMorseFunction_isMorse
#check @trineShearMorseField_exists_metric
#check @trineShearMorseField_isMorseSmale
#check @trineShearMorseField_morseBoundary_zero
#check @trineShearMorsePoint
#check @trineShearCoordinates
#check @trineShearCoordinates_point
#check @trineShearMorseFunction_criticalPoints
#check @trineShearMorsePoint_critical
#check @trineShearMorsePoint_index
#check @trineShearMorsePoint_zero
#check @trineShearMorseSliceEquiv
#check @trineShearMorse_stableOne_iff
#check @triangleFirstIncidence_of_evaluationEquivalence
#check @nonconstantTriangleDiscs
#check @nonconstantTriangleDiscs_nonconstant
#check @nonconstantTriangleDiscs_sum_class
#check @triangleDiscList_class_zero_iff_nil
#check @OperationFamily.DiscClassAccounting
#check @OperationFamily.NonconstantDiscs
#check @OperationFamily.discClassAccounting_nonconstantDiscs
#check @OperationFamily.nonconstantDiscs_filtered
#check @OperationFamily.class_zero_iff_empty_discs
#check @OperationFamily.zeroClassEquivEmptyDiscs
#check @OperationFamily.zeroClassCoefficient_eq_emptyDiscs
#check @OperationFamily.weightedLaurentCoefficient_zero_eq_emptyDiscs
#check @OperationFamily.zeroClassUnaryCoefficient_eq_morseCount

-- Every public declaration, including definitions and conditional theorems.
#print axioms antidiagonalMaslov_ne_two
#print axioms antidiagonalMaslovTwoEvaluationFiber_isEmpty
#print axioms card_antidiagonalMaslovTwoEvaluationFiber
#print axioms OperationFamily.trineMorseParity_of_emptyDiscs
#print axioms OperationFamily.trineCupAtZeroClass_of_emptyDiscs
#print axioms triangleAccepted_of_discComponents
#print axioms trineCohomologyBasis_cup
#print axioms trineCohomologyBasis_cup_coefficient
#print axioms cliffordUnaryIncidence_of_countedGeometricFibres
#print axioms CliffordGeometry.CircleModel
#print axioms CliffordGeometry.circleField
#print axioms CliffordGeometry.circleField_adapted
#print axioms CliffordGeometry.productField
#print axioms CliffordGeometry.productField_adapted
#print axioms CliffordGeometry.productField_isMorseSmale
#print axioms CliffordGeometry.productField_morseBoundary_zero
#print axioms CliffordGeometry.productField_flow_apply
#print axioms CliffordGeometry.productField_exists_metric
#print axioms CliffordGeometry.PureFlowFibre
#print axioms CliffordGeometry.pureFlowFibre_finite
#print axioms CliffordGeometry.pureFlowFibre_count_zero
#print axioms cliffordCircleFinrankFact
#print axioms cliffordCircleCharts
#print axioms cliffordCircleManifold
#print axioms cliffordComponentClass_maslov_nonneg
#print axioms cliffordComponentClass_eq_zero_of_maslov_zero
#print axioms cliffordComponentClass_zero_iff
#print axioms cliffordDisc_constant_of_class_zero
#print axioms cliffordComponentClass_maslovTwo_support
#print axioms cliffordHemisphereClass_maslov
#print axioms cliffordHemisphereClass_ne_zero
#print axioms cliffordHemisphereClass_injective
#print axioms cliffordUnary_componentClass_support
#print axioms cliffordCriticalPoint
#print axioms CliffordInputCell
#print axioms CliffordOutputCell
#print axioms CliffordHemisphereIncidence
#print axioms cliffordHemisphereIncidence_removal
#print axioms cliffordHemisphereIncidenceEquiv
#print axioms cliffordHemisphereIncidence_card
#print axioms cliffordHemisphereIncidence_finite
#print axioms equatorDisc_coordinate_nonneg
#print axioms equatorDisc_maslov_nonneg
#print axioms equatorDisc_class_zero_of_maslov_zero
#print axioms equatorDisc_two_le_maslov
#print axioms equatorDisc_positiveClass
#print axioms equatorComponents_maslov_lower_bound
#print axioms oneCircleUnary_length_le_one
#print axioms oneCircleUnary_nonempty_classification
#print axioms hemisphereBoundary_injective
#print axioms TwiceMarkedHemisphereDiscs
#print axioms DistinctCirclePairs
#print axioms twiceMarkedEvaluation
#print axioms TwiceMarkedReparametrization
#print axioms twiceMarkedReparametrization_iff_evaluation_eq
#print axioms twiceMarkedHemisphereSetoid
#print axioms TwiceMarkedHemisphereModuli
#print axioms TwiceMarkedHemisphereModuli.mk
#print axioms TwiceMarkedHemisphereModuli.mk_eq_mk_iff
#print axioms twiceMarkedHemisphereEvaluationEquiv
#print axioms twiceMarkedHemisphereEvaluationEquiv_mk
#print axioms twiceMarkedHemisphereFibreEquiv
#print axioms twiceMarkedHemisphereFibre_card
#print axioms exists_circleHeight_adapted
#print axioms circleHeight_poles_ne
#print axioms cliffordInputCell_iff_stable
#print axioms cliffordOutputCell_iff_unstable
#print axioms circleHeight_morseBoundary_zero
#print axioms CliffordFlowHemisphereIncidence
#print axioms cliffordFlowHemisphereIncidenceEquiv
#print axioms cliffordFlowHemisphereIncidence_card
#print axioms cliffordFlowHemisphereIncidence_finite
#print axioms cliffordMaslovTwoUnaryEntry
#print axioms cliffordMaslovTwoUnaryEntry_eq
#print axioms cliffordMaslovTwoUnaryEntry_zero
#print axioms CirclePearlTraceStep
#print axioms circlePearlTraceStep_height_le
#print axioms circlePearlTrace_height_le
#print axioms CliffordTraceRealization
#print axioms untouchedCoordinateMonotonicity_of_trace
#print axioms cliffordUnary_classification_of_trace
#print axioms CliffordMorseSpace
#print axioms cliffordProductHeight
#print axioms isMorse_cliffordProductHeight
#print axioms mem_criticalPoints_cliffordProductHeight_iff
#print axioms cliffordMorsePoint
#print axioms cliffordMorsePoint_critical
#print axioms cliffordMorsePoint_index
#print axioms cliffordMorseGeneratorEquiv
#print axioms cliffordMorseGeneratorEquiv_index
#print axioms cliffordMorseGeneratorsFintype
#print axioms cliffordMorseGenerators_card
#print axioms morseBoundary_product_zero
#print axioms exists_finProduct_morseBoundary_zero
#print axioms exists_cliffordProduct_morseBoundary_zero
#print axioms hemisphereBoundary_complement_eq
#print axioms HemisphereEvaluationPairs
#print axioms ProductTwiceMarkedDiscs
#print axioms productTwiceMarkedEvaluation
#print axioms ProductTwiceMarkedReparametrization
#print axioms productTwiceMarkedReparametrization_iff_evaluation_eq
#print axioms productTwiceMarkedSetoid
#print axioms ProductTwiceMarkedModuli
#print axioms ProductTwiceMarkedModuli.mk
#print axioms ProductTwiceMarkedModuli.mk_eq_mk_iff
#print axioms productTwiceMarkedEvaluationEquiv
#print axioms productTwiceMarkedEvaluationEquiv_mk
#print axioms productTwiceMarkedFibreEquiv
#print axioms productTwiceMarkedFibre_card
#print axioms RoundLocal.roundTorusCoordinates
#print axioms RoundLocal.roundTorusCoordinates_symm_val
#print axioms RoundLocal.roundTorusCoordinates_val
#print axioms RoundLocal.torusParamPoint
#print axioms RoundLocal.roundTorusCoordinates_param
#print axioms RoundLocal.roundComplexPair
#print axioms RoundLocal.roundPair
#print axioms RoundLocal.roundRelativeClass_roundtrip
#print axioms RoundLocal.roundHemisphereClass
#print axioms RoundLocal.roundHemisphereClass_complex
#print axioms RoundLocal.roundComplexDisc
#print axioms RoundLocal.roundComplexDisc_relClass
#print axioms RoundLocal.roundStandardDisc
#print axioms RoundLocal.roundStandardDisc_relClass
#print axioms RoundLocal.RoundTwiceMarkedDiscs
#print axioms RoundLocal.roundTwiceMarkedComplex
#print axioms RoundLocal.roundTwiceMarked_reparametrized_iff
#print axioms RoundLocal.RoundTwiceMarkedModuli
#print axioms RoundLocal.roundTwiceMarkedToComplex
#print axioms RoundLocal.roundTwiceMarkedComplexEquiv
#print axioms RoundLocal.roundTwiceMarkedComplexEquiv_evaluation
#print axioms RoundLocal.RoundHemisphereIncidence
#print axioms RoundLocal.roundHemisphereIncidenceEquiv
#print axioms RoundLocal.roundHemisphereIncidence_card
#print axioms RoundLocal.roundHemisphereIncidence_finite
#print axioms roundTorusCoordinates_eq
#print axioms roundHemisphereClass_eq
#print axioms RoundTwiceMarkedModuli
#print axioms roundTwiceMarkedComplexEquiv
#print axioms roundTwiceMarkedComplexEquiv_evaluation
#print axioms RoundHemisphereIncidence
#print axioms roundHemisphereIncidenceEquiv
#print axioms roundHemisphereIncidence_card
#print axioms roundHemisphereIncidence_finite
#print axioms cliffordComponentClass
#print axioms cliffordCoordinateDegree
#print axioms cliffordTotalDegree
#print axioms cliffordCoordinateDegree_nonneg
#print axioms cliffordCoordinateDegree_zero_boundary_eq
#print axioms cliffordTotalDegree_nonneg
#print axioms cliffordComponentClass_maslov
#print axioms UntouchedCoordinateMonotonicity
#print axioms clifford_removed_card_le_totalDegree
#print axioms cliffordUnary_totalDegree_le_one
#print axioms cliffordUnary_maslov_le_two
#print axioms cliffordUnary_length_le_one
#print axioms cliffordUnary_nonempty_classification
#print axioms OperationFamily.rigidIndex_of_discComponents
#print axioms triangleAccepted_of_projectiveSlices
#print axioms triangleAccepted_of_geometricLocalFibres
#print axioms Cup.inputField
#print axioms Cup.inputField_adapted
#print axioms Cup.inputField_exists_metric
#print axioms Cup.FlowNode
#print axioms Cup.flowNode_iff_flagCondition
#print axioms Cup.flowNode_iff_affineNormalMap_zero
#print axioms Cup.FlowFibre
#print axioms Cup.flowFibreEquivFlagFibre
#print axioms Cup.flowFibreUnique
#print axioms Cup.card_flowFibre
#print axioms OperationFamily.trineCupAtZeroClass_of_flowFibres
#print axioms Cup.vandermonde
#print axioms Cup.valueDiffeomorph
#print axioms Cup.reverseValues
#print axioms Cup.reverseValueDiffeomorph
#print axioms Cup.FlagCondition
#print axioms Cup.LinearCondition
#print axioms Cup.flagCondition_mk_iff
#print axioms Cup.polynomialCoefficients
#print axioms Cup.polynomialCoefficients_leading
#print axioms Cup.polynomialCoefficients_condition
#print axioms Cup.linearEquations_eq_smul
#print axioms Cup.linearCondition_eq_smul
#print axioms Cup.constraintMap
#print axioms Cup.constraintMap_ker
#print axioms Cup.constraintMap_rank
#print axioms Cup.flagPoint
#print axioms Cup.flagPoint_mem
#print axioms Cup.flagCondition_unique
#print axioms Cup.flagFibreUnique
#print axioms Cup.card_flagFibre
#print axioms projectiveReflection_fixed_of_not_mem_affineOpen
#print axioms projectiveFlow_not_mem_affineOpen
#print axioms projectiveMomentLocalChart_source_subset
#print axioms projectiveMomentLocalChart_coord_zero_iff
#print axioms affineChart_zero_iff_not_mem_affineOpen
#print axioms rp3_coordinateLine_critical
#print axioms rp3LocalChart_weight_neg_iff
#print axioms rp3SymmetricField_stable_not_mem_affineOpen
#print axioms rp3SymmetricField_stable_mem_affineOpen
#print axioms rp3SymmetricField_mem_stableSet_iff
#print axioms rp3SymmetricField_unstable_not_mem_affineOpen
#print axioms rp3SymmetricField_unstable_mem_affineOpen
#print axioms rp3SymmetricField_mem_unstableSet_iff
#print axioms rp3AdjacentVector
#print axioms rp3AdjacentVector_ne_zero
#print axioms rp3AdjacentPoint
#print axioms rp3AdjacentPoint_mem_affineOpen_iff
#print axioms rp3_coordinateLine_value
#print axioms rp3Function_adjacentPoint
#print axioms rp3AdjacentPoint_mem_slice
#print axioms rp3SymmetricField_adjacentSliceEquivBool
#print axioms rp3SymmetricField_adjacentSlice_finite
#print axioms rp3SymmetricField_adjacentSlice_card
#print axioms rp3SymmetricField_adjacentSlice_count_zero
#print axioms projectiveMomentScale
#print axioms sq_projectiveMomentScale
#print axioms projectiveMomentScale_pos
#print axioms projectiveMomentCoord
#print axioms projectiveMomentCoord_apply
#print axioms projectiveMomentMorseChart
#print axioms projectiveMomentMorseChart_toChart
#print axioms projectiveMomentMorseChart_source
#print axioms projectiveMomentMorseChart_coord
#print axioms projectiveMomentMorseChart_weight
#print axioms projectiveMomentMorseChart_toChart_smul
#print axioms projectiveMomentCoord_smul
#print axioms projectiveMomentMorseChart_euclideanForm_smul
#print axioms projectiveMomentChartDomain
#print axioms isOpen_projectiveMomentChartDomain
#print axioms coordinateLine_mem_projectiveMomentChartDomain
#print axioms projectiveMomentLocalChart
#print axioms exists_signs_invariant_projectiveMetric_explicitCharts
#print axioms exists_signs_invariant_contMDiffRiemannianMetric_projectiveMomentFunction
#print axioms exists_projectiveAdaptedField_explicitCharts
#print axioms exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul
#print axioms rp3LocalChart
#print axioms exists_rp3_reflection_adapted_normalForm
#print axioms exists_rp3_reflection_adapted
#print axioms rp3SymmetricField
#print axioms rp3SymmetricField_adapted
#print axioms rp3SymmetricField_reflection
#print axioms rp3SymmetricField_normalForm
#print axioms projectiveReflection_ne_on_slice
#print axioms projectiveReflection_mem_slice
#print axioms projectiveTrajectorySlice_pairing
#print axioms finite_count_zero_of_involutive
#print axioms projectiveTrajectorySlice_count_zero
#print axioms radialChart
#print axioms radialChart_source
#print axioms coe_radialChart
#print axioms coe_radialChart_symm
#print axioms radialChart_target
#print axioms radialChart_apply
#print axioms radialChart_symm_apply
#print axioms contDiff_radialChart
#print axioms contDiffOn_radialChart_symm
#print axioms radialChart_smul
#print axioms instSMulCommClassProjectiveSigns
#print axioms projectiveSigns_mem_affineOpen_iff
#print axioms projectiveSigns_coordinateLine
#print axioms projectiveReflection_fixed_in_affineOpen
#print axioms projectiveMomentFunction_signs
#print axioms chartSigns
#print axioms chartSigns_apply
#print axioms affineChart_signs_smul
#print axioms projectiveReflection
#print axioms projectiveReflection_apply
#print axioms projectiveReflection_involutive
#print axioms projectiveReflection_coordinateLine
#print axioms projective_coordinateLine_ne
#print axioms projectiveMomentFunction_reflection
#print axioms rp3SymmetricField_saddles_transverse
#print axioms rp3SymmetricField_morseSmale
#print axioms rp3SymmetricField_isMorseSmale
#print axioms rp3SymmetricField_morseBoundaryCoeff_zero
#print axioms rp3SymmetricField_morseBoundary_zero
#print axioms projectiveRotationHomeomorph
#print axioms projectiveFrameHomeomorph
#print axioms projectiveTrineHomeomorph
#print axioms projectiveRotationHomeomorph_matrix_mk
#print axioms contMDiff_projectiveRotationMatrix
#print axioms contMDiff_projectiveFrameHomeomorph
#print axioms contMDiff_projectiveTrineHomeomorph
#print axioms quaternionProjectorOfRotation
#print axioms quaternionProjectorOfRotation_projective
#print axioms contMDiff_trineRotationMatrix
#print axioms quaternionProjectorOfRotation_trine
#print axioms contMDiff_projectiveTrineHomeomorph_symm
#print axioms projectiveTrineDiffeomorph
#print axioms trineProjectiveMorseFunction
#print axioms trineProjective_adapted_mpullback
#print axioms trineMorseParity_of_projectiveSlices
#print axioms morseSlicePullbackEquiv
#print axioms morseBoundary_pullback_zero
#print axioms OperationFamily.nullary_index_window
#print axioms OperationFamily.nullary_other_isEmpty
#print axioms OperationFamily.nullary_class_support
#print axioms emptyTriangleFamily
#print axioms emptyTriangleFamily_finite
#print axioms emptyTriangleFamily_rigidIndex
#print axioms emptyTriangleFamily_positiveClasses
#print axioms emptyTriangleFamily_not_nullaryComparison
#print axioms triangleDisc_maslov_nonneg_and_zero_iff_constant
#print axioms triangleDisc_two_le_maslov
#print axioms triangleDisc_class_zero_iff_maslov_zero
#print axioms trineDiagonalDifference_ne_zero
#print axioms trineDiagonalDifference_maslov_zero
#print axioms triangleDisc_class_ne_diagonalDifference
#print axioms triangleDiscFamily_area_eq_pi_mul_maslov
#print axioms triangleDiscFamily_maslov_zero_iff_constant
#print axioms triangleDiscFamily_class_zero_iff_constant
#print axioms triangleDiscFamily_class_zero_or_maslov_pos
#print axioms triangleDiscFamily_maslovTwo_unique_nonconstant
#print axioms OperationFamily.positiveClasses_of_discComponents
#print axioms Cup.insertTangent
#print axioms Cup.NormalTarget
#print axioms Cup.normalLinearMap
#print axioms Cup.normalLinearMap_injective
#print axioms Cup.normalLinearMap_surjective
#print axioms Cup.normalLinearEquiv
#print axioms Cup.finrank_normalTarget
#print axioms Cup.affineNormalMap
#print axioms Cup.hasFDerivAt_affineNormalMap
#print axioms Cup.bijective_fderiv_affineNormalMap
#print axioms Cup.normalAnchorSet
#print axioms Cup.isOpen_normalAnchorSet
#print axioms Cup.flagPoint_mem_normalAnchorSet
#print axioms Cup.flagCondition_iff_affineNormalMap_zero
#print axioms Cup.flagPoint_normalTransversality
#print axioms Incidence.shear
#print axioms Incidence.shearDiffeomorph
#print axioms Incidence.shearDiffeomorph_coordinateLine
#print axioms Incidence.shearField
#print axioms Incidence.shearField_adapted
#print axioms Incidence.shearField_stable_iff
#print axioms Incidence.ShearStableOne
#print axioms Incidence.shearStableOne_iff
#print axioms Incidence.shearStableOne_mk_iff
#print axioms Incidence.axialBoundary_mem_shearStableOne_iff
#print axioms Incidence.axialBoundary_not_mem_canonicalStableOne
#print axioms Incidence.axialDisc_normalized
#print axioms Incidence.axialBasePoint
#print axioms Incidence.axialBasePoint_projective
#print axioms Incidence.triangleNormalizedDisc_eqOn_axial
#print axioms Incidence.triangleTwoMarked_secondEvaluation_eq_axial
#print axioms Incidence.TwoMarkedIncidenceFibre
#print axioms Incidence.twoMarkedIncidenceFibreUnique
#print axioms Incidence.card_twoMarkedIncidenceFibre
#print axioms Incidence.twoMarkedIncidenceEquivEvaluationFibre
#print axioms Incidence.twoMarkedIncidenceEquivEvaluationFibre_class
#print axioms Incidence.referenceBoundary
#print axioms Incidence.referenceBoundary_val
#print axioms Incidence.referenceBoundary_frame
#print axioms Incidence.normalizeRotation
#print axioms Incidence.axialDisc
#print axioms Incidence.axialBoundary
#print axioms Incidence.axialBoundary_eval
#print axioms Incidence.axialBoundary_one
#print axioms Incidence.axialBoundary_frame
#print axioms Incidence.axialBoundary_projector_coordinates
#print axioms Incidence.axialAxis
#print axioms Incidence.axialAxis_ne_zero
#print axioms Incidence.axialBoundary_antipode
#print axioms Incidence.axialBoundary_not_mem_affineOpen_zero_iff
#print axioms Incidence.axialBoundary_not_mem_affineOpen_one
#print axioms Incidence.axialBoundary_projector_normal_entries
#print axioms Incidence.normalFactor
#print axioms Incidence.axialBoundary_affineNormal
#print axioms Incidence.hasDerivAt_axialBoundary_affineNormal
#print axioms Incidence.axialBoundary_affineNormal_derivative_ne_zero
#print axioms Incidence.stableOneNormalNeighbourhood
#print axioms Incidence.isOpen_stableOneNormalNeighbourhood
#print axioms Incidence.axialBoundary_antipode_mem_normalNeighbourhood
#print axioms Incidence.shearStableOne_iff_affineNormal_zero
#print axioms Incidence.axialBoundary_stableOne_normalTransversality
#print axioms Parametric.trineMobiusCoordinates
#print axioms Parametric.TrineMobiusRegularBoundaryChart
#print axioms Parametric.exists_trineMobiusRegularBoundaryChart
#print axioms Parametric.sourceParameter
#print axioms Parametric.boundaryParameter
#print axioms Parametric.sourceMultiplier
#print axioms Parametric.map_rotatingLine_boundaryParameter
#print axioms Parametric.trineMobiusFrame
#print axioms Parametric.trineMobiusTangentPlanes
#print axioms Parametric.trineMobiusFrame_map
#print axioms Parametric.trineMobiusTangent_regular
#print axioms Parametric.triangleRotatedReference_normalized
#print axioms Parametric.exists_trineMobiusRepresentation
#print axioms Parametric.exists_trineRegularBoundaryChart_of_maslovTwo
#print axioms triangleClassFibreUnique
#print axioms triangleClassEvaluation_bijective
#print axioms triangleClassModuliEquiv
#print axioms triangleNormalized_eqOn_of_evaluation_eq
#print axioms triangleEvaluationFibreEquiv
#print axioms triangleEvaluationFibreEquiv_class
#print axioms triangleEvaluationCount_eq_one
#print axioms triangleEvaluationCycle_eq_sum
#print axioms triangleSweepClass_eq_boundary
#print axioms triangleBoundaryCycle
#print axioms triangleMarkedCycleComparison_boundaryCycle
#print axioms triangleNullaryRealization_of_enumeration
#print axioms triangleNullaryComparison_of_enumeration
#print axioms HemisphereRegularBoundaryChart
#print axioms exists_hemisphereRegularBoundaryChart
#print axioms exists_hemisphereRegularBoundaryChart_of_maslovTwo
#print axioms trineTangentKernel_eq_rotationOrbit
#print axioms trineTangentKernel_spanned_by_rotations
#print axioms triangleFirstMark
#print axioms TriangleSecondMark
#print axioms TriangleTwoMarkedFibre
#print axioms isEmpty_triangleTwoMarkedFibre_of_not_basis
#print axioms triangleNormalizedDisc
#print axioms triangleNormalizedDisc_normalized
#print axioms triangleNormalizedDisc_firstMark
#print axioms triangleNormalizedDisc_evaluation
#print axioms triangleTwoMarkedDisc
#print axioms triangleTwoMarkedOrbit
#print axioms triangleTwoMarkedOrbit_injective
#print axioms triangleTwoMarkedOrbit_surjective
#print axioms triangleTwoMarkedFibreEquiv
#print axioms triangleTwoMarkedFibreEquiv_orbit
#print axioms triangleTwoMarked_secondEvaluation
#print axioms triangleDiscBoundaryCircleMap
#print axioms triangleDiscBoundaryCircleMap_apply
#print axioms triangleDiscBoundaryCircleMap_congr
#print axioms triangleNormalizedDisc_boundaryCircle_unique
#print axioms triangleTwoMarked_secondEvaluation_eq_circle
#print axioms triangleSecondEvaluationLoop
#print axioms triangleSecondEvaluationLoop_basepoint
#print axioms triangleSecondEvaluationLoop_interior
#print axioms triangleDiscBoundaryCircleMap_pushforward
#print axioms triangleSecondEvaluationLoop_homology
#print axioms triangleSecondEvaluationCycle
#print axioms triangleSecondEvaluationCycle_eq_boundary
#print axioms triangleClasswiseSecondEvaluationCycle
#print axioms triangleMarkedCycleComparison_secondEvaluationCycle
#print axioms triangleBoundaryCycle_eq_secondEvaluationCycle
#print axioms TriangleRegularBoundaryChart
#print axioms exists_triangleRegularBoundaryChart
#print axioms triangleReferenceMarkedDisc
#print axioms triangleReferenceMarkedDisc_mark
#print axioms triangleReferenceMarkedDisc_apply
#print axioms triangleRotatedReference
#print axioms triangleRotatedReference_mark
#print axioms triangleRotatedReference_apply
#print axioms triangleRotatedReference_mem_productChart
#print axioms triangleRotatedReference_chartCoordinates
#print axioms triangleChartLagrangian_physicalRotation
#print axioms exists_triangleRotatedReference
#print axioms trineSymmetricField
#print axioms trineSymmetricField_adapted
#print axioms trineProjectiveMorseFunction_isMorse
#print axioms trineSymmetricField_isMorseSmale
#print axioms trineSymmetricField_morseBoundary_zero
#print axioms trineMorseCriticalPoint
#print axioms trineProjectiveMorseFunction_criticalPoints
#print axioms trineMorseCriticalPoint_index
#print axioms trineMorseSliceEquiv
#print axioms Incidence.shearFunction_isMorse
#print axioms Incidence.shearField_isMorseSmale
#print axioms Incidence.shearField_morseBoundary_zero
#print axioms Incidence.shearMorseSliceEquiv
#print axioms trineShearMorseFunction
#print axioms trineShearMorseField
#print axioms trineShearMorseField_adapted
#print axioms trineShearMorseFunction_isMorse
#print axioms trineShearMorseField_exists_metric
#print axioms trineShearMorseField_isMorseSmale
#print axioms trineShearMorseField_morseBoundary_zero
#print axioms trineShearMorsePoint
#print axioms trineShearCoordinates
#print axioms trineShearCoordinates_point
#print axioms trineShearMorseFunction_criticalPoints
#print axioms trineShearMorsePoint_critical
#print axioms trineShearMorsePoint_index
#print axioms trineShearMorsePoint_zero
#print axioms trineShearMorseSliceEquiv
#print axioms trineShearMorse_stableOne_iff
#print axioms triangleFirstIncidence_of_evaluationEquivalence
#print axioms nonconstantTriangleDiscs
#print axioms nonconstantTriangleDiscs_nonconstant
#print axioms nonconstantTriangleDiscs_sum_class
#print axioms triangleDiscList_class_zero_iff_nil
#print axioms OperationFamily.DiscClassAccounting
#print axioms OperationFamily.NonconstantDiscs
#print axioms OperationFamily.discClassAccounting_nonconstantDiscs
#print axioms OperationFamily.nonconstantDiscs_filtered
#print axioms OperationFamily.class_zero_iff_empty_discs
#print axioms OperationFamily.zeroClassEquivEmptyDiscs
#print axioms OperationFamily.zeroClassCoefficient_eq_emptyDiscs
#print axioms OperationFamily.weightedLaurentCoefficient_zero_eq_emptyDiscs
#print axioms OperationFamily.zeroClassUnaryCoefficient_eq_morseCount

end JainFirst.PaperFaithful.Pearl2
