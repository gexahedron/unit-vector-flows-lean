module

import all JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.PaperFaithful.Pearl2.RegularityHomogeneous
import all JainFirst.PaperFaithful.Pearl2.RegularityModels
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
import all JainFirst.PaperFaithful.Pearl2.RegularityHemisphere
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceTransverse
import all JainFirst.PaperFaithful.Pearl2.RegCupTransverse
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamFrame
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamCharts
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamModels

/-! Exact signatures and kernel dependencies for the explicit J0 geometry. -/

#check @JainFirst.PaperFaithful.Pearl2.triangleClassFibreUnique
#print axioms JainFirst.PaperFaithful.Pearl2.triangleClassFibreUnique

#check @JainFirst.PaperFaithful.Pearl2.triangleClassEvaluation_bijective
#print axioms JainFirst.PaperFaithful.Pearl2.triangleClassEvaluation_bijective

#check @JainFirst.PaperFaithful.Pearl2.triangleClassModuliEquiv
#print axioms JainFirst.PaperFaithful.Pearl2.triangleClassModuliEquiv

#check @JainFirst.PaperFaithful.Pearl2.triangleNormalized_eqOn_of_evaluation_eq
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNormalized_eqOn_of_evaluation_eq

#check @JainFirst.PaperFaithful.Pearl2.triangleEvaluationFibreEquiv
#print axioms JainFirst.PaperFaithful.Pearl2.triangleEvaluationFibreEquiv

#check @JainFirst.PaperFaithful.Pearl2.triangleEvaluationFibreEquiv_class
#print axioms JainFirst.PaperFaithful.Pearl2.triangleEvaluationFibreEquiv_class

#check @JainFirst.PaperFaithful.Pearl2.triangleEvaluationCount_eq_one
#print axioms JainFirst.PaperFaithful.Pearl2.triangleEvaluationCount_eq_one

#check @JainFirst.PaperFaithful.Pearl2.triangleEvaluationCycle_eq_sum
#print axioms JainFirst.PaperFaithful.Pearl2.triangleEvaluationCycle_eq_sum

#check @JainFirst.PaperFaithful.Pearl2.triangleSweepClass_eq_boundary
#print axioms JainFirst.PaperFaithful.Pearl2.triangleSweepClass_eq_boundary

#check @JainFirst.PaperFaithful.Pearl2.triangleBoundaryCycle
#print axioms JainFirst.PaperFaithful.Pearl2.triangleBoundaryCycle

#check @JainFirst.PaperFaithful.Pearl2.triangleMarkedCycleComparison_boundaryCycle
#print axioms JainFirst.PaperFaithful.Pearl2.triangleMarkedCycleComparison_boundaryCycle

#check @JainFirst.PaperFaithful.Pearl2.triangleNullaryRealization_of_enumeration
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNullaryRealization_of_enumeration

#check @JainFirst.PaperFaithful.Pearl2.triangleNullaryComparison_of_enumeration
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNullaryComparison_of_enumeration

#check @JainFirst.PaperFaithful.Pearl2.trineTangentKernel_eq_rotationOrbit
#print axioms JainFirst.PaperFaithful.Pearl2.trineTangentKernel_eq_rotationOrbit

#check @JainFirst.PaperFaithful.Pearl2.trineTangentKernel_spanned_by_rotations
#print axioms JainFirst.PaperFaithful.Pearl2.trineTangentKernel_spanned_by_rotations

#check @JainFirst.PaperFaithful.Pearl2.TriangleRegularBoundaryChart
#print axioms JainFirst.PaperFaithful.Pearl2.TriangleRegularBoundaryChart

#check @JainFirst.PaperFaithful.Pearl2.exists_triangleRegularBoundaryChart
#print axioms JainFirst.PaperFaithful.Pearl2.exists_triangleRegularBoundaryChart

#check @JainFirst.PaperFaithful.Pearl2.triangleFirstMark
#print axioms JainFirst.PaperFaithful.Pearl2.triangleFirstMark

#check @JainFirst.PaperFaithful.Pearl2.TriangleSecondMark
#print axioms JainFirst.PaperFaithful.Pearl2.TriangleSecondMark

#check @JainFirst.PaperFaithful.Pearl2.TriangleTwoMarkedFibre
#print axioms JainFirst.PaperFaithful.Pearl2.TriangleTwoMarkedFibre

#check @JainFirst.PaperFaithful.Pearl2.isEmpty_triangleTwoMarkedFibre_of_not_basis
#print axioms JainFirst.PaperFaithful.Pearl2.isEmpty_triangleTwoMarkedFibre_of_not_basis

#check @JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc

#check @JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_normalized
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_normalized

#check @JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_firstMark
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_firstMark

#check @JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_evaluation
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_evaluation

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedDisc
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedDisc

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedOrbit
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedOrbit

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedOrbit_injective
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedOrbit_injective

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedOrbit_surjective
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedOrbit_surjective

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedFibreEquiv
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedFibreEquiv

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedFibreEquiv_orbit
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarkedFibreEquiv_orbit

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarked_secondEvaluation
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarked_secondEvaluation

#check @JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap
#print axioms JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap

#check @JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap_apply
#print axioms JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap_apply

#check @JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap_congr
#print axioms JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap_congr

#check @JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_boundaryCircle_unique
#print axioms JainFirst.PaperFaithful.Pearl2.triangleNormalizedDisc_boundaryCircle_unique

#check @JainFirst.PaperFaithful.Pearl2.triangleTwoMarked_secondEvaluation_eq_circle
#print axioms JainFirst.PaperFaithful.Pearl2.triangleTwoMarked_secondEvaluation_eq_circle

#check @JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop
#print axioms JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop

#check @JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop_basepoint
#print axioms JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop_basepoint

#check @JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop_interior
#print axioms JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop_interior

#check @JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap_pushforward
#print axioms JainFirst.PaperFaithful.Pearl2.triangleDiscBoundaryCircleMap_pushforward

#check @JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop_homology
#print axioms JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationLoop_homology

#check @JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationCycle
#print axioms JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationCycle

#check @JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationCycle_eq_boundary
#print axioms JainFirst.PaperFaithful.Pearl2.triangleSecondEvaluationCycle_eq_boundary

#check @JainFirst.PaperFaithful.Pearl2.triangleClasswiseSecondEvaluationCycle
#print axioms JainFirst.PaperFaithful.Pearl2.triangleClasswiseSecondEvaluationCycle

#check @JainFirst.PaperFaithful.Pearl2.triangleMarkedCycleComparison_secondEvaluationCycle
#print axioms JainFirst.PaperFaithful.Pearl2.triangleMarkedCycleComparison_secondEvaluationCycle

#check @JainFirst.PaperFaithful.Pearl2.triangleBoundaryCycle_eq_secondEvaluationCycle
#print axioms JainFirst.PaperFaithful.Pearl2.triangleBoundaryCycle_eq_secondEvaluationCycle

#check @JainFirst.PaperFaithful.Pearl2.triangleReferenceMarkedDisc
#print axioms JainFirst.PaperFaithful.Pearl2.triangleReferenceMarkedDisc

#check @JainFirst.PaperFaithful.Pearl2.triangleReferenceMarkedDisc_mark
#print axioms JainFirst.PaperFaithful.Pearl2.triangleReferenceMarkedDisc_mark

#check @JainFirst.PaperFaithful.Pearl2.triangleReferenceMarkedDisc_apply
#print axioms JainFirst.PaperFaithful.Pearl2.triangleReferenceMarkedDisc_apply

#check @JainFirst.PaperFaithful.Pearl2.triangleRotatedReference
#print axioms JainFirst.PaperFaithful.Pearl2.triangleRotatedReference

#check @JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_mark
#print axioms JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_mark

#check @JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_apply
#print axioms JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_apply

#check @JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_mem_productChart
#print axioms JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_mem_productChart

#check @JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_chartCoordinates
#print axioms JainFirst.PaperFaithful.Pearl2.triangleRotatedReference_chartCoordinates

#check @JainFirst.PaperFaithful.Pearl2.triangleChartLagrangian_physicalRotation
#print axioms JainFirst.PaperFaithful.Pearl2.triangleChartLagrangian_physicalRotation

#check @JainFirst.PaperFaithful.Pearl2.exists_triangleRotatedReference
#print axioms JainFirst.PaperFaithful.Pearl2.exists_triangleRotatedReference

#check @JainFirst.PaperFaithful.Pearl2.HemisphereRegularBoundaryChart
#print axioms JainFirst.PaperFaithful.Pearl2.HemisphereRegularBoundaryChart

#check @JainFirst.PaperFaithful.Pearl2.exists_hemisphereRegularBoundaryChart
#print axioms JainFirst.PaperFaithful.Pearl2.exists_hemisphereRegularBoundaryChart

#check @JainFirst.PaperFaithful.Pearl2.exists_hemisphereRegularBoundaryChart_of_maslovTwo
#print axioms JainFirst.PaperFaithful.Pearl2.exists_hemisphereRegularBoundaryChart_of_maslovTwo

#check @JainFirst.PaperFaithful.Pearl2.Incidence.referenceBoundary
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.referenceBoundary

#check @JainFirst.PaperFaithful.Pearl2.Incidence.referenceBoundary_val
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.referenceBoundary_val

#check @JainFirst.PaperFaithful.Pearl2.Incidence.referenceBoundary_frame
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.referenceBoundary_frame

#check @JainFirst.PaperFaithful.Pearl2.Incidence.normalizeRotation
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.normalizeRotation

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialDisc
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialDisc

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_eval
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_eval

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_one
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_one

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_frame
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_frame

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_projector_coordinates
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_projector_coordinates

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialAxis
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialAxis

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialAxis_ne_zero
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialAxis_ne_zero

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_antipode
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_antipode

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_not_mem_affineOpen_zero_iff
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_not_mem_affineOpen_zero_iff

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_not_mem_affineOpen_one
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_not_mem_affineOpen_one

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shear
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shear

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearDiffeomorph
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearDiffeomorph

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearDiffeomorph_coordinateLine
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearDiffeomorph_coordinateLine

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearField
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearField

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearField_adapted
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearField_adapted

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearField_stable_iff
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearField_stable_iff

#check @JainFirst.PaperFaithful.Pearl2.Incidence.ShearStableOne
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.ShearStableOne

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearStableOne_iff
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearStableOne_iff

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearStableOne_mk_iff
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearStableOne_mk_iff

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_mem_shearStableOne_iff
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_mem_shearStableOne_iff

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_not_mem_canonicalStableOne
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_not_mem_canonicalStableOne

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialDisc_normalized
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialDisc_normalized

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBasePoint
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBasePoint

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBasePoint_projective
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBasePoint_projective

#check @JainFirst.PaperFaithful.Pearl2.Incidence.triangleNormalizedDisc_eqOn_axial
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.triangleNormalizedDisc_eqOn_axial

#check @JainFirst.PaperFaithful.Pearl2.Incidence.triangleTwoMarked_secondEvaluation_eq_axial
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.triangleTwoMarked_secondEvaluation_eq_axial

#check @JainFirst.PaperFaithful.Pearl2.Incidence.TwoMarkedIncidenceFibre
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.TwoMarkedIncidenceFibre

#check @JainFirst.PaperFaithful.Pearl2.Incidence.twoMarkedIncidenceFibreUnique
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.twoMarkedIncidenceFibreUnique

#check @JainFirst.PaperFaithful.Pearl2.Incidence.card_twoMarkedIncidenceFibre
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.card_twoMarkedIncidenceFibre

#check @JainFirst.PaperFaithful.Pearl2.Incidence.twoMarkedIncidenceEquivEvaluationFibre
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.twoMarkedIncidenceEquivEvaluationFibre

#check @JainFirst.PaperFaithful.Pearl2.Incidence.twoMarkedIncidenceEquivEvaluationFibre_class
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.twoMarkedIncidenceEquivEvaluationFibre_class

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_projector_normal_entries
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_projector_normal_entries

#check @JainFirst.PaperFaithful.Pearl2.Incidence.normalFactor
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.normalFactor

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_affineNormal
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_affineNormal

#check @JainFirst.PaperFaithful.Pearl2.Incidence.hasDerivAt_axialBoundary_affineNormal
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.hasDerivAt_axialBoundary_affineNormal

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_affineNormal_derivative_ne_zero
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_affineNormal_derivative_ne_zero

#check @JainFirst.PaperFaithful.Pearl2.Incidence.stableOneNormalNeighbourhood
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.stableOneNormalNeighbourhood

#check @JainFirst.PaperFaithful.Pearl2.Incidence.isOpen_stableOneNormalNeighbourhood
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.isOpen_stableOneNormalNeighbourhood

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_antipode_mem_normalNeighbourhood
#print axioms
  JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_antipode_mem_normalNeighbourhood

#check @JainFirst.PaperFaithful.Pearl2.Incidence.shearStableOne_iff_affineNormal_zero
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.shearStableOne_iff_affineNormal_zero

#check @JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_stableOne_normalTransversality
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.axialBoundary_stableOne_normalTransversality

#check @JainFirst.PaperFaithful.Pearl2.Cup.insertTangent
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.insertTangent

#check @JainFirst.PaperFaithful.Pearl2.Cup.NormalTarget
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.NormalTarget

#check @JainFirst.PaperFaithful.Pearl2.Cup.normalLinearMap
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.normalLinearMap

#check @JainFirst.PaperFaithful.Pearl2.Cup.normalLinearMap_injective
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.normalLinearMap_injective

#check @JainFirst.PaperFaithful.Pearl2.Cup.normalLinearMap_surjective
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.normalLinearMap_surjective

#check @JainFirst.PaperFaithful.Pearl2.Cup.normalLinearEquiv
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.normalLinearEquiv

#check @JainFirst.PaperFaithful.Pearl2.Cup.finrank_normalTarget
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.finrank_normalTarget

#check @JainFirst.PaperFaithful.Pearl2.Cup.affineNormalMap
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.affineNormalMap

#check @JainFirst.PaperFaithful.Pearl2.Cup.hasFDerivAt_affineNormalMap
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.hasFDerivAt_affineNormalMap

#check @JainFirst.PaperFaithful.Pearl2.Cup.bijective_fderiv_affineNormalMap
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.bijective_fderiv_affineNormalMap

#check @JainFirst.PaperFaithful.Pearl2.Cup.normalAnchorSet
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.normalAnchorSet

#check @JainFirst.PaperFaithful.Pearl2.Cup.isOpen_normalAnchorSet
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.isOpen_normalAnchorSet

#check @JainFirst.PaperFaithful.Pearl2.Cup.flagPoint_mem_normalAnchorSet
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.flagPoint_mem_normalAnchorSet

#check @JainFirst.PaperFaithful.Pearl2.Cup.flagCondition_iff_affineNormalMap_zero
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.flagCondition_iff_affineNormalMap_zero

#check @JainFirst.PaperFaithful.Pearl2.Cup.flagPoint_normalTransversality
#print axioms JainFirst.PaperFaithful.Pearl2.Cup.flagPoint_normalTransversality

#check @JainFirst.PaperFaithful.Pearl2.Parametric.sourceParameter
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.sourceParameter

#check @JainFirst.PaperFaithful.Pearl2.Parametric.boundaryParameter
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.boundaryParameter

#check @JainFirst.PaperFaithful.Pearl2.Parametric.sourceMultiplier
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.sourceMultiplier

#check @JainFirst.PaperFaithful.Pearl2.Parametric.map_rotatingLine_boundaryParameter
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.map_rotatingLine_boundaryParameter

#check @JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusFrame
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusFrame

#check @JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusTangentPlanes
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusTangentPlanes

#check @JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusFrame_map
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusFrame_map

#check @JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusTangent_regular
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusTangent_regular

#check @JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusCoordinates
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.trineMobiusCoordinates

#check @JainFirst.PaperFaithful.Pearl2.Parametric.TrineMobiusRegularBoundaryChart
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.TrineMobiusRegularBoundaryChart

#check @JainFirst.PaperFaithful.Pearl2.Parametric.exists_trineMobiusRegularBoundaryChart
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.exists_trineMobiusRegularBoundaryChart

#check @JainFirst.PaperFaithful.Pearl2.Parametric.triangleRotatedReference_normalized
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.triangleRotatedReference_normalized

#check @JainFirst.PaperFaithful.Pearl2.Parametric.exists_trineMobiusRepresentation
#print axioms JainFirst.PaperFaithful.Pearl2.Parametric.exists_trineMobiusRepresentation

#check @JainFirst.PaperFaithful.Pearl2.Parametric.exists_trineRegularBoundaryChart_of_maslovTwo
#print axioms
  JainFirst.PaperFaithful.Pearl2.Parametric.exists_trineRegularBoundaryChart_of_maslovTwo
