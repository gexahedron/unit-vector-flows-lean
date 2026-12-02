module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.ChangeOfVariables
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.ConformalData
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.HostMaps
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.HostTransport
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.FibreConjugation
public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.TransportExports

/-!
# Axiom audit for package A of node `cap-degree` (host transports of the cap operators)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11 (the cap
operator does not depend on where the cap is attached). Every theorem of the modules owned by
agent `cd-transport` (`ChangeOfVariables`, `ConformalData`, `HostMaps`, `HostTransport`,
`FibreConjugation`, `TransportExports`), in particular the interface exports `transportK`,
`transportOut`, `transportFibre`, depends at most on `propext`, `Classical.choice`, `Quot.sound`.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_apply'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_apply'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetConformal_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_jetConformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_jetConformal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_jetConformal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_jetConformal_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.targetConformal_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.targetConformal_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.targetConformal_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.targetConformal_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.targetConformal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.targetConformal_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_targetConformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_targetConformal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_targetConformal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_targetConformal_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capSymbol_jetConformal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capSymbol_jetConformal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mul_eq_re_smul_add_im_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mul_eq_re_smul_add_im_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.I_mul_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.I_mul_mul_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_restrictScalars_toSpanSingleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_restrictScalars_toSpanSingleton

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.polygonMeasure_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.polygonMeasure_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.injOn_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.injOn_openDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.map_le_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.map_le_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.quasiMeasurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.quasiMeasurePreserving

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.memLp_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.memLp_jet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.memLp_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.memLp_target

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.jetMap_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.jetMap_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toLp_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toLp_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.weightedJet_pullField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.weightedJet_pullField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.jetMap_mapsTo_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.jetMap_mapsTo_core

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toW1p_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toW1p_val

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toW1p_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toW1p_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_comp_toW1p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_comp_toW1p

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toW1p_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toW1p_left

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toLp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.toLp_left

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.IsInversePair.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.IsInversePair.symm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_isFredholm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_isFredholm_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ConformalPullback.capOperator_index_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.CapChart.deriv_mul_invDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.CapChart.deriv_mul_invDeriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capAffine_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capAffine_im

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capAffine_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capAffine_re

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capAffine_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capAffine_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_capAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_capAffine

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_capAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_capAffine

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.measurable_capAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.measurable_capAffine

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capRadius_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capRadius_scale

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capWeightExponent_capAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capWeightExponent_capAffine

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_capFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_capFactor

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_eq_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_capFactor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_capFactor_bounds

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_im_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_im_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_im_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_mem_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_mem_openDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.toFun_capHostMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.toFun_capHostMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_contDiffAt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_capHostMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_capHostMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_left

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHostMap_side

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capFactorLower_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capFactorLower_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_bounds

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHost_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHost_first

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capHost_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capHost_density

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_mul_capFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capFactor_mul_capFactor

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPullback_isInversePair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPullback_isInversePair

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capSobolevData_capOperator_isFredholm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capSobolevData_capOperator_isFredholm_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capSobolevData_capOperator_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capSobolevData_capOperator_index_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_inv_puncture_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_inv_puncture_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.normSq_inv_puncture_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.normSq_inv_puncture_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_puncture_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_puncture_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inv_puncture_mul_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inv_puncture_mul_ne_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ne_puncture_zero_of_mem_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ne_puncture_zero_of_mem_openDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mem_surface_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mem_surface_zero_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cayley_inverseCayley'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cayley_inverseCayley'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cylindricalFactor_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cylindricalFactor_identity

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputMobius_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputMobius_left

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputMobius_den' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputMobius_den

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputMobius_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputMobius_right

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.im_I_mul_one_add_div_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.im_I_mul_one_add_div_one_sub

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputHalfPlaneCoordinate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputHalfPlaneCoordinate_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_outputHalfPlaneCoordinate'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_outputHalfPlaneCoordinate'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_halfPlaneInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_halfPlaneInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffAt_halfPlaneInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffAt_halfPlaneInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.measurable_outputHalfPlaneCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.measurable_outputHalfPlaneCoordinate

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.measurable_halfPlaneInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.measurable_halfPlaneInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneInv_outputHalfPlaneCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneInv_outputHalfPlaneCoordinate

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputHalfPlaneCoordinate_halfPlaneInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputHalfPlaneCoordinate_halfPlaneInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_halfPlaneInv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_halfPlaneInv_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneInv_ne_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneInv_ne_puncture

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cylindricalFactor_mul_halfPlaneDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cylindricalFactor_mul_halfPlaneDeriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneChart_toFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneChart_toFun

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneChart_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.halfPlaneChart_factor

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInvDen_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInvDen_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.normSq_outputCapInvNum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.normSq_outputCapInvNum

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_outputCapInv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_outputCapInv_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_outputCapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_outputCapInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapDenominator_outputCapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapDenominator_outputCapInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapDenominator_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapDenominator_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInv_ne_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInv_ne_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInv_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInv_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoord_im_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoord_im_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInv_outputCapCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapInv_outputCapCoord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoord_outputCapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoord_outputCapInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_outputCapCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_outputCapCoord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_outputCapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hasDerivAt_outputCapInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffAt_outputCapInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffAt_outputCapInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapFactor_mul_outputCapDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapFactor_mul_outputCapDeriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.ne_firstInput_of_mem_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.ne_firstInput_of_mem_openDisc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapChart_toFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapChart_toFun

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapChart_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapChart_factor

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_capHostMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_capHostMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCapCoordinate_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCapCoordinate_eq_chart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoordinate_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoordinate_eq_chart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.output_pos'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.output_pos'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCapSobolevData_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCapSobolevData_eq_chart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapSobolevData_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapSobolevData_eq_chart

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCap_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCap_transport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCap_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCap_transport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetFibre_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetFibre_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capSymbol_jetFibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capSymbol_jetFibre

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.weightedJet_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.weightedJet_fibre

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.fibre_mapsTo_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.fibre_mapsTo_core

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.fibreW1p_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.fibreW1p_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_comp_fibreW1p' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_comp_fibreW1p

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.fibre_planes_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.fibre_planes_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.fibre_planes_le_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.fibre_planes_le_symm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_fibre_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_fibre_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_fibre_isFredholm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_fibre_isFredholm_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_fibre_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capOperator_fibre_index_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCap_fibre_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCap_fibre_transport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCap_fibre_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCap_fibre_transport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capJ_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capJ_mul_self

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.transportK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.transportK

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.transportOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.transportOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.transportFibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.transportFibre
