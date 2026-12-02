module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.BodyFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Setup
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Loop
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.BodyCarrier
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.StripMaps
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.DiscSetup
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.DiscMaps
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.StripSide
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.DiscTargets
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Jets
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdOne
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdCross
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdDisc
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdCross4
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdTargets
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdTargets2
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdTargets3
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.CommStrip
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.CommDisc
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Assembly
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Final

/-!
# Axiom audit for the gluing formula GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9) for a strip body capped at
both ends, proved by excision into the closed disc of the host. Every exported theorem of the modules of
`Degree/Gluing/` depends at most on `propext`, `Classical.choice`, `Quot.sound`; in particular
**`gzIdentity : GZIdentity R V`**.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzCosIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzCosIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzSinIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzSinIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzCosOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzCosOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzSinOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzSinOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzBody' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzBody

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCosIn_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCosIn_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCosIn_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCosIn_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinOut_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinOut_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCosOut_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCosOut_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCosOut_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCosOut_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinOut_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinOut_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.abs_gzBody_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.abs_gzBody_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_sq_add

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_mul_sinIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_mul_sinIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_mul_sinOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_mul_sinOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_mul_sinOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_mul_sinOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.differentiable_sframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.differentiable_sframe

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_sframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_sframe

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_add

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_of_eventually_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_of_eventually_const

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_bound

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.radius_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.radius_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.center_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.center_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.center_zero_eq_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.center_zero_eq_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.radius_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.radius_zero_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.firstInput_ne_zero' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.firstInput_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.two_input_lt_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.two_input_lt_output

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzShift_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzShift_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exp_pi_mul_gzShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exp_pi_mul_gzShift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.strip_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.strip_zero_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mem_pairSurface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mem_pairSurface_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairSurface_subset_inputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairSurface_subset_inputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairSurface_subset_outputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairSurface_subset_outputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.openDisc_subset_pairSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.openDisc_subset_pairSurface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.halfPlane_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.halfPlane_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.displacement_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.displacement_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.displacement_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.displacement_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_firstInput_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_firstInput_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffAt_gzCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffAt_gzCoord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_mem_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_mem_closedStrip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.strip_gzCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.strip_gzCoord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.strip_mem_pairSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.strip_mem_pairSurface

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_circle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_eq_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCoord_eq_side

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.strip_gzCoord_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.strip_gzCoord_side

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.endDepth_firstInput_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.endDepth_firstInput_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripLog_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripLog_ofReal_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_zero_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.endDepth_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.endDepth_zero_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.puncture_zero_ne_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.puncture_zero_ne_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCapPlanes_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCapPlanes_circle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapPlanes_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapPlanes_circle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_isLagrangian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_puncture_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_puncture_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_puncture_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_puncture_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_of_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_of_mid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_cases

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_eq_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_eq_Z

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_eq_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_eq_input

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_eq_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_eq_output

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFamily_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFamily_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.frame_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.frame_basis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.finrank_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.finrank_lagrangian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_localBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_localBasis

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFamily_hasLocalSmoothBases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFamily_hasLocalSmoothBases

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_gzLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_gzLoop

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_smooth

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capBodyFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capBodyFrame_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capBodyFrame_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capBodyFrame_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripFibreJetField_capBodyFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripFibreJetField_capBodyFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzBody_jet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzBody_jet_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hasCompactSupport_bodyCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hasCompactSupport_bodyCut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.tsupport_bodyCut_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.tsupport_bodyCut_subset

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_bodyCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_bodyCut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capBodyFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capBodyFrame_spec

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_capBodyFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_capBodyFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.body_hρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.body_hρ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.body_shift_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.body_shift_gt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyFrame_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyFrame_maps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyFrame_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.shiftPlanes_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.shiftPlanes_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.shiftPlanes_unshift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.shiftPlanes_unshift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyShiftRead_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyShiftRead_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyShiftWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyShiftWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyRead_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyRead_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyReadY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyReadY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyWriteY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyWriteY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.translateY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.translateY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripFibreJetField_comp_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripFibreJetField_comp_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzSinOut_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzSinOut_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzSinOut_jet_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzSinOut_jet_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzSinIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzSinIn_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinIn_sq_add_cos_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinIn_sq_add_cos_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bound_fderiv_excisionSin_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bound_fderiv_excisionSin_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe_sinIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe_sinIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe_sinOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe_sinOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_sframe_field

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sinIn_maps_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sinIn_maps_in

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sinOut_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sinOut_maps

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zInRead_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zInRead_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zInWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zInWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOutRead_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOutRead_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOutWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOutWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zInReadY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zInReadY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOutReadY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOutReadY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOutWriteY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOutWriteY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capScalarOf_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capScalarOf_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capTargetOf_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capTargetOf_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_capScalarOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_capScalarOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_capTargetOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_capTargetOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_capTargetInvOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_capTargetInvOf

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cap_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cap_conj

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.GZHyp.principal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.GZHyp.principal_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzΛ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzΛ_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzΛ_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzΛ_smooth

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.surface_subset_closedBall'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.surface_subset_closedBall'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_gzChi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_gzChi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_compact_gzChi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_compact_gzChi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eventually_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capRegion_subset_inputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capRegion_subset_inputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capRegion_subset_outputCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capRegion_subset_outputCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_ne_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_ne_zero_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_ne_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_ne_zero_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.strip_side_mem_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.strip_side_mem_circle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzF_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzF_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyFwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyFwd_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyFwd_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyFwd_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyFwd_deriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyBwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyBwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyBwd_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyBwd_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInFwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutFwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInBwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInBwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutBwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutBwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzInFwd_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzInFwd_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzInFwd_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzInFwd_deriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutFwd_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutFwd_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutFwd_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutFwd_deriv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzInBwd_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzInBwd_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutBwd_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutBwd_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinIn_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinIn_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinIn_sinOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinIn_sinOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinOut_sinIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_sinOut_sinIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.GZHyp.hρ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.GZHyp.hρ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.GZHyp.hρ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.GZHyp.hρ'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zInRead_zInWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zInRead_zInWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zInRead_zOutWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zInRead_zOutWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOutRead_zOutWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOutRead_zOutWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOutRead_zInWrite_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOutRead_zInWrite_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_read_write_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_read_write_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_read_write_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_read_write_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_sq_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_read_writeY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_read_writeY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_read_writeY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_read_writeY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyTgt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyTgt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyTgtInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzBodyTgtInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyTgt_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyTgt_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyTgtInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBodyTgtInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInTgt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInTgt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutTgt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutTgt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInTgtInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInTgtInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutTgtInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutTgtInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzInTgt_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzInTgt_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutTgt_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutTgt_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzInTgtInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzInTgtInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutTgtInv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutTgtInv_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.discBackwardJet_forward_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.discBackwardJet_forward_ratio

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_stripFibreJetField_discBackwardJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_stripFibreJetField_discBackwardJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_discBackwardJet_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_discBackwardJet_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_discBackwardJet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_discBackwardJet_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_jetSign_discBackwardJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_jetSign_discBackwardJet

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_exists_affine_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_exists_affine_field

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_fderiv_chartCoordinate_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_fderiv_chartCoordinate_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_strip_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_strip_zero_fun

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_fderiv_strip_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_fderiv_strip_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_coord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_coord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_eq_neg_Sin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_eq_neg_Sin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzCoord

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzChiS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_gzChiS

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChiS_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChiS_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_surface_subset_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_surface_subset_pair

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_germ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_germ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_germ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_bwd_fwd_same_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_bwd_fwd_same_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_bwd_fwd_zero_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_bwd_fwd_zero_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzBody_jet_eq_zero_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzBody_jet_eq_zero_low

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzBody_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_gzBody_partition

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzChi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzChi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzSigmaIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzSigmaIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzSigmaOut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.differentiableAt_gzSigmaOut

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_field_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_field_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetMul_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetMul_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_body_jetMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_body_jetMul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzB₃₁_gzA₁₃_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzB₃₁_gzA₁₃_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzB₄₁_gzA₁₄_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzB₄₁_gzA₁₄_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_mul_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaIn_mul_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_inOut_germ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_inOut_germ_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_outIn_germ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_outIn_germ_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_write_read_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_write_read_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_write_read_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_write_read_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂In_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂In_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_jetMul_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_jetMul_sq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_outputCap_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_outputCap_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂Out_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂Out_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.signedStripTailLength_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.signedStripTailLength_false

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_in

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.strip_zero_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.strip_zero_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_jetLift_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_jetLift_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_jetLift_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_jetLift_bridge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_mul_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_mul_germ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mul_gzChi_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mul_gzChi_germ

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSin_weight_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSout_weight_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_ratio_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_ratio_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_ratio_out'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_ratio_out'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetSign_eq_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetSign_eq_neg_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eventually_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eventually_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_bodyBwd_outFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_bodyBwd_outFwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzB₃₁_gzA₂₃_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzB₃₁_gzA₂₃_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzB₄₁_gzA₂₄_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzB₄₁_gzA₂₄_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₁

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_outBwd_bodyFwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_outBwd_bodyFwd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_in'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_in'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_out'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_cross_out'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripCosFrameRev_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripCosFrameRev_shift

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripCosFrame_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripCosFrame_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₂

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sframe_jet_fst

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripFibreJetField_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripFibreJetField_fst

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jetSign_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jetSign_fst

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.discBackwardJet_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.discBackwardJet_fst

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_A_symm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_A_symm_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_of_body_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_of_body_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA₁₃_gzB₃₁_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA₁₃_gzB₃₁_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA₁₃_gzB₄₁_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA₁₃_gzB₄₁_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA₂₃_gzB₄₂_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA₂₃_gzB₄₂_value

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₃

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_sframe_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_sframe_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_chain

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄_in

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capScalarOf_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capScalarOf_cross

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capTargetOf_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capTargetOf_cross

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capTargetInvOf_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capTargetInvOf_cross

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTarget_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTarget_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTarget_inv'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTarget_inv'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTargetOut_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTargetOut_inv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTargetOut_inv'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_capTargetOut_inv'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_mul_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_mul_body

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzB₃₁Y_gzA₁₃Y_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzB₃₁Y_gzA₁₃Y_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₁Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₁Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_writeY_readY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapIn_writeY_readY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_writeY_readY_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCapOut_writeY_readY_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_eq0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigmaOut_eq0

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₂Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzChi_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_ecos_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_ecos_out

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₁Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₁Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_hΓ0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_hΓ0

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_ein' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_ein

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOne₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₂Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₂Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₃Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₃Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCross₄Y

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.isCompactOperator_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.isCompactOperator_prodMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.isCompactOperator_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.isCompactOperator_prod

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.deriv_eq_zero_of_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.deriv_eq_zero_of_const

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_valueCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.memLp_top_valueCoeff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₂₄_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₂₄_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_deriv_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinIn_deriv_supp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSinOut_deriv_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSinOut_deriv_supp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.valueCoeff_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.valueCoeff_tail

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₁₄_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₁₄_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_dbarScalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_dbarScalar

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_cap_commutator_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_cap_commutator_pt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.bodyWriteY0_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.bodyWriteY0_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzD₃_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzD₃_ae

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzSigma_fderivWithin_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzSigma_fderivWithin_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_gzCapCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiffOn_gzCapCoeff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInWide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzInWide

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutWide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_gzOutWide

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₂₃_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₂₃_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_deriv_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzBody_deriv_supp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_comm13_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_comm13_pt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₁₃_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCommutator₁₃_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_index_eq_zero_of_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_index_eq_zero_of_isInvertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_index_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_index_prodMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gz_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gz_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzIdentity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzIdentity
