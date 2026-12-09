module

public import JainFirst.Unconditional.Polygon.Caps.Excision.JetLift
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscMapsCutoff
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscMaps
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentities
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentitiesNeck
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentitiesBridge
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscCommutators

/-!
# Axiom audit for the disc half of node `linear-excision`

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9) and (12.3); McDuff–Salamon,
*J-holomorphic curves*, Theorem C.1.10. Every exported declaration of the modules owned by agent
`excision-disc` (`JetLift`, `DiscMapsCutoff`, `DiscMaps`, `DiscIdentities`, `DiscIdentitiesNeck`,
`DiscIdentitiesBridge`, `DiscCommutators`) depends only on `propext`, `Classical.choice`,
`Quot.sound`.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetMul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.weightedJet_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.weightedJet_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.weightedJet_clm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.weightedJet_clm_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_smul_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_smul_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_add

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_forward

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue_backward

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.backward_forward_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.backward_forward_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.forward_backward_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.forward_backward_value_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_eq_stripFibreJetField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_eq_stripFibreJetField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_stripFibreJetField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_stripFibreJetField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_nonpos_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_nonpos_of_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.mem_surface_iff'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.mem_surface_iff'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.openDisc_subset_surface'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.openDisc_subset_surface'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_of_not_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_puncture

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_of_not_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_cos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_zero_of_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_zero_of_deep

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_zero_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_zero_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_zero_of_ne

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_sq_add

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_mul_capCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_mul_capCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_mul_capCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_mul_capCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyRegionOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyRegionOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capRegionOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capRegionOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyRegionOf_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyRegionOf_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eq_zero_of_not_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eq_zero_of_not_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capRegionOf_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capRegionOf_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isCompact_of_compl_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isCompact_of_compl_mem_nhds

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isCompact_bodyRegionOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isCompact_bodyRegionOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isCompact_capRegionOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isCompact_capRegionOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.eventually_mem_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.eventually_mem_surface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_bodyFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_bodyFormula

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_capFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_capFormula

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_bodyCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_bodyCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_capCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_capCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eventuallyEq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eventuallyEq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_bodyCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_bodyCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_capCutoffOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffAt_capCutoffOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCapCutoffOf_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCapCutoffOf_eventuallyEq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_mul_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_mul_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_sq_add_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_sq_add_eventuallyEq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCutoffOf_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capCutoffOf_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discSourceSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discSourceSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discTargetSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discTargetSpace

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCut_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCut_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCut_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCut_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyFieldInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyFieldInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFieldInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapFieldInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyTargetField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyTargetField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyTargetFieldInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyTargetFieldInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetFieldInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapTargetFieldInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.surface_subset_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.surface_subset_closedBall

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionPolyCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionPolyCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.contDiffOn_excisionCapCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capRegion_subset_capSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capRegion_subset_capSurface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.selectedSobolev_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.selectedSobolev_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyCutoff_ne_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyCutoff_ne_zero_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapCutoff_ne_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapCutoff_ne_zero_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discA₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discA₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃_deriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discB₃₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discB₃₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discA₁₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discA₁₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₁₃Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discB₃₁Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discB₃₁Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capDataₖ_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capDataₖ_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapForward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapForward

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapBackward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapBackward

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Out_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Out_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Out_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Out_deriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃In' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃In

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃In_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃In_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃In_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃In_deriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Out_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Out_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂In' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂In

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂In_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂In_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapTargetInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapTargetInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃OutY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃OutY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃OutY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃OutY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃InY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃InY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃InY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃InY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂OutY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂OutY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂OutY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂OutY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂InY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂InY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂InY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂InY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Y_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Y_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Y_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_forward_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discBackwardJet_forward_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discForwardValue_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionPolyField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionPolyField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionPolyFieldInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionPolyFieldInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionCapField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionCapField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionCapFieldInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_excisionCapFieldInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyField_comp_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionPolyField_comp_eventuallyEq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapField_comp_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapField_comp_self

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapField_comp_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCapField_comp_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCap_backward_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCap_backward_forward

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂Out_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂Out_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂In_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂In_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_partition_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_partition_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.openDisc_mem_capSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.openDisc_mem_capSurface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capTargetInv_sum_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capTargetInv_sum_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capTargetInv_sum_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capTargetInv_sum_in

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂OutY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂OutY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂InY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂InY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excision_partition_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excision_partition_target

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_neg_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetMul_neg_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionNeck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionNeck_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionNeck_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionGaugeInv_capGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionGaugeInv_capGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capGaugeInv_excisionGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capGaugeInv_excisionGauge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetInv_capTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionTargetInv_capTarget

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.bodyCap_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.bodyCap_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_windowFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_windowFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₁Field_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₁Field_eventuallyEq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₂Field_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₂Field_eventuallyEq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₁Field_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₁Field_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₂Field_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₂Field_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.neck_depth_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.neck_depth_bounds

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCapData_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCapData_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCapData_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCapData_neck

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₁_jet_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₁_jet_in

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₁_jet_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₁_jet_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₂_jet_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₂_jet_in

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.cross₂_jet_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.cross₂_jet_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁_discA₂₃In' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁_discA₂₃In

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁_discA₂₃Out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁_discA₂₃Out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂In_discA₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂In_discA₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Out_discA₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂Out_discA₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y_discA₂₃InY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y_discA₂₃InY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y_discA₂₃OutY' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₁Y_discA₂₃OutY

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂InY_discA₁₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂InY_discA₁₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂OutY_discA₁₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discB₃₂OutY_discA₁₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCross₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCross₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCross₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCross₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCross₁Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCross₁Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCross₂Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCross₂Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_add'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_const_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_const_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_windowFrame_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.differentiableAt_windowFrame_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_cos_add_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.stripFibreJetField_cos_add_sin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_stripFibreJetField_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.jetLift_eq_stripFibreJetField_neg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCos_sq_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.tsupport_excisionCos_sq_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_endInterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_endInterior

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endImage_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endImage_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_nonpos_of_not_endImage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.endDepth_nonpos_of_not_endImage

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁Y_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₁Y_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.fderiv_chartCoordinate_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.inputCap_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.inputCap_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.outputCap_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.outputCap_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂In_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂In_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂Out_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂Out_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂InY_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂InY_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂OutY_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discOne₂OutY_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.dbarScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.dbarScalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.conjWirtingerPartL_smulRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.conjWirtingerPartL_smulRight

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.dbarScalar_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.dbarScalar_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuous_dbarScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuous_dbarScalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_dbarMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_dbarMultiplier

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isCompactOperator_mult_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isCompactOperator_mult_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.dbarL_ae'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.dbarL_ae'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.isCompactOperator_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.isCompactOperator_finset_sum

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_affine_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_affine_field

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₁₃_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₁₃_pointwise

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₁₃_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₁₃_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionWideCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionWideCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discWide₁₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discWide₁₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionPolyDbar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionPolyDbar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₁₃_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₁₃_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_capField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionCoefficientFun_capField

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discA₂₃_deriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise_in

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_pointwise_all

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.excisionWideCapCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.excisionWideCapCutoff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.wideCut_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.wideCut_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capRegionOf_subset_capSurface'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capRegionOf_subset_capSurface'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapWide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.exists_discCapWide

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionCapDbar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.continuousOn_excisionCapDbar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.capMult_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.capMult_pointwise

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Excision.discCommutator₂₃_isCompact
