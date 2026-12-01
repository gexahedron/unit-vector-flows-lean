module

public import JainFirst.Unconditional.Polygon.Caps.Excision.GaugeAlgebra
public import JainFirst.Unconditional.Polygon.Caps.Excision.TotallyRealFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscTransplant
public import JainFirst.Unconditional.Polygon.Caps.Excision.SelectedBody
public import JainFirst.Unconditional.Polygon.Caps.Excision.SelectedEndGauge
public import JainFirst.Unconditional.Polygon.Caps.Excision.ExcisionGauge
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedPlanes

/-!
# Axiom audit for the excision package of node `linear-excision`

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9) and (12.3); McDuff–Salamon,
*J-holomorphic curves*, Theorem C.1.10. Every exported declaration of the excision modules owned by
agent `excision` depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.conjWirtingerPartL_apply'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.conjWirtingerPartL_apply'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.clm_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.clm_apply_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.apply_add_I_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.apply_add_I_smul_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.gauge_sub_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.gauge_sub_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.gauge_row_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.gauge_row_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cap_row_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cap_row_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_complexEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_complexEquiv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.imagUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.imagUnit

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realSubspace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realSubspace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_realSubspace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_realSubspace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realPartL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realPartL

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realPartL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realPartL_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realPartL_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realPartL_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realPartL_I_smul_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realPartL_I_smul_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realSubspace_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realSubspace_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.basisFrameL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.basisFrameL

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.realFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.realFrame_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame_single

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.map_realSubspace_basisFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.map_realSubspace_basisFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.basisFrame_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isUnit_realFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isUnit_realFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.basisProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.basisProjection

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.projection_eq_basisProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.projection_eq_basisProjection

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_basisProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_basisProjection

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuous_realFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuous_realFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.HasLocalSmoothBases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.HasLocalSmoothBases

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.circleProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.circleProjection

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.circleProjection_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.circleProjection_circle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.HasLocalSmoothBases.isSmoothTotallyRealBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.HasLocalSmoothBases.isSmoothTotallyRealBoundary

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_interval_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_interval_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.circleLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.circleLoop

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.circlePlanes_circleLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.circlePlanes_circleLoop

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isMaximalTotallyReal_map_of_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isMaximalTotallyReal_map_of_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.linearIndependent_frame_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.linearIndependent_frame_basis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_surface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_surface_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_polygonMeasure_le_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_polygonMeasure_le_disc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_disc_le_polygonMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_disc_le_polygonMeasure

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_indicator_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.memLp_top_indicator_clm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discForwardDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discForwardDeriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discForwardDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discForwardDeriv_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polygonEuclideanJetCoefficient_weightedJet_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polygonEuclideanJetCoefficient_weightedJet_openDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_eq_zero_of_notMem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discForward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discForward

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardDir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardDir

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_fderiv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discPairL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discPairL

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discPairL_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discPairL_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.derivativeL_ae_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.derivativeL_ae_of_contDiff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_clm_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_clm_prod

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discBackward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discBackward

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_polygonTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_polygonTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyACS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyACS

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyB

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBody_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBody_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selected_partner_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selected_partner_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedReplacementRow_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedReplacementRow_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_mul_self

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_tame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_tame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_tame_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyJ_tame_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedRefJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedRefJ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.zero_mem_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.zero_mem_surface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.finrank_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.finrank_fibre

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedRefEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedRefEquiv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedRefEquiv_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedRefEquiv_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBody_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBody_isUnit

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_selectedBodyGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_selectedBodyGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGaugeInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGaugeInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGauge_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGaugeInv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGaugeInv_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGaugeInv_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedBodyGaugeInv_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_selectedBodyGaugeInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_selectedBodyGaugeInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endP

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endJ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endBeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endBeta

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endJ_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endJ_mul_self

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_endInterior_of_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_endInterior_of_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepRow_eq_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepRow_eq_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endChart_mem_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endChart_mem_surface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endHalfStrip_of_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endHalfStrip_of_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_zero_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_zero_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_T_eq_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_T_eq_open

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_jetPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_jetPrincipal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_small_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_small_open

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.closure_openStrip_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.closure_openStrip_inter

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_depth_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isOpen_depth_gt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_bodyJ_endChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_bodyJ_endChart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_T_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_T_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endP_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endP_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endP_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endP_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endP_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endP_mul_self

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.start_lt_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.start_lt_of_collar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endDeep_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endDeep_of_collar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_endP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_endP

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endP

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_small

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endBeta_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endBeta_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endFrame_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endFrame_isUnit

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endFrame_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endFrame_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetPrincipal_selectedDeepSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetPrincipal_selectedDeepSymbol

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endStar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endStar_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endStar_depth

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endStar_mem_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endStar_mem_openStrip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endStar_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endStar_collar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endStar_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endStar_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endHat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endHat

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endFrame_endStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endFrame_endStar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endHat_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endHat_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endGauge_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endGauge_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endTransition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endTransition

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endTransition_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endTransition_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endTransition_endStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endTransition_endStar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endLambda

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endRetract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endRetract

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPatched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPatched

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endCollar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endCollar_subset_endDeep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endCollar_subset_endDeep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endChart_mem_surface_of_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endChart_mem_surface_of_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endFrameInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endFrameInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_bodyGauge_endChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_bodyGauge_endChart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_bodyGaugeInv_endChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_bodyGaugeInv_endChart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endTransition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endTransition

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.signedStripTailLength_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.signedStripTailLength_add_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endLambda_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endLambda_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endLambda_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endLambda_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endLambda_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endLambda_eq_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.signedStripTailLength_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.signedStripTailLength_sub

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endRetract_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endRetract_depth

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endRetract_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endRetract_snd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endRetract_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endRetract_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_eq_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_eq_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_eq_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_eq_end

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_eq_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_eq_formula

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endPatched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_endPatched

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endJ_endJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endJ_endJ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inverse_two_smul_endJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inverse_two_smul_endJ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endGauge_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endGauge_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endStructure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endStructure

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_endStructure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_endStructure

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endStructure_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endStructure_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_eq_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_eq_signed

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_nonpos_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_nonpos_of_ne

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepDepth_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedDeepDepth_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_eq_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_eq_end

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.sum_ite_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.sum_ite_single

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.sum_ite_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.sum_ite_none

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.other_inactive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.other_inactive

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_eq_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_eq_end

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_eq_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_eq_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_eq_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionJ_eq_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_mem_endCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.chartCoordinate_mem_endCollar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endChart_chartCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endChart_chartCoordinate

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_complex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionGauge_summand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionGauge_summand

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.injective_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.injective_of_isUnit

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.injective_inverse_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.injective_inverse_of_isUnit

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isMaximalTotallyReal_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isMaximalTotallyReal_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isMaximalTotallyReal_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isMaximalTotallyReal_of_disjoint

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_C_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_C_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_Ci_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedEnd_Ci_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endHat_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endHat_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endGauge_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endGauge_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endTransition_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endTransition_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPatched_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGauge_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endJ_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endJ_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endJ_planes_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endJ_planes_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endP_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endP_margin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_near

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endPrincipal_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_collar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.polygonPlanes_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.gluedPolygonPlane_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.gluedPolygonPlane_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapGauge_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.gluedInputCapPlane_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.gluedInputCapPlane_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.gluedOutputCapPlane_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.gluedOutputCapPlane_isMaximalTotallyReal
