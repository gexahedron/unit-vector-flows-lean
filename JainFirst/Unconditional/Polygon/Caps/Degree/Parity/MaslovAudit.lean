module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.MaslovFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.CircleParam
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.LoopFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.LoopMaslov
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.BasePath
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.ReversePath

/-!
# Axiom audit for step C1 of node `cap-degree` (agent `cd-maslov`)

Maslov indices of the glued loop of GZ (Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g; McDuff–Salamon,
Appendix C.3): every exported theorem of the modules `Degree/Parity/{MaslovFrames, CircleParam, LoopFrames, LoopMaslov,
BasePath, ReversePath}` depends exactly on `propext`, `Classical.choice`, `Quot.sound`. The exports of the step are
`gzLoop_maslovIndex_even_iff_det`, `gzLoop_maslovIndex_odd_iff_det`, `gzLoop_maslovIndex_even_iff_orientation`,
`gzLoop_maslovIndex_even_iff_of_orientations` (parity, both directions), `gzLoop_maslovIndex_base` (`μ = -rk`) and
`gzLoop_maslovIndex_reverse` (`μ = 0` for a path and its reverse).
-/


/-! ### `MaslovFrames` -/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_unitToCircle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_unitToCircle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_isMaximalTotallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_isMaximalTotallyReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.maslovIndex_eq_of_circlePlanes_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.maslovIndex_eq_of_circlePlanes_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.rotatedFrameLoop_maslovIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.rotatedFrameLoop_maslovIndex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sub_eq_maslovIndex_mul_pi_of_rotatedFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sub_eq_maslovIndex_mul_pi_of_rotatedFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.maslovIndex_even_iff_of_rotatedFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.maslovIndex_even_iff_of_rotatedFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.smul_eq_re_smul_add_im_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.smul_eq_re_smul_add_im_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.complexOfCommute_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.complexOfCommute_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.restrictScalars_complexOfCommute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.restrictScalars_complexOfCommute

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.complexEquivOfCommute_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.complexEquivOfCommute_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.complexEquivOfCommute_toLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.complexEquivOfCommute_toLinearMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_complexEquivOfCommute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_complexEquivOfCommute


/-! ### `CircleParam` -/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.coe_outputPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.coe_outputPoint

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.coe_outputPoint_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.coe_outputPoint_mul_exp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_puncture_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_puncture_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exp_two_mul_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exp_two_mul_I

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exp_two_mul_I_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exp_two_mul_I_ne_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inverseCayley_exp_two_mul_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inverseCayley_exp_two_mul_I

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputHalfPlaneCoordinate_puncture_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputHalfPlaneCoordinate_puncture_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.puncture_mul_ne_puncture_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.puncture_mul_ne_puncture_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_puncture_mul_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_puncture_mul_ne_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzR_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzR_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzC_eq_affineOutputAnchor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzC_eq_affineOutputAnchor

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzR_eq_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzR_eq_input

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.two_mul_gzR_lt_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.two_mul_gzR_lt_output

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutput_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutput_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzHalfPlane_firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzHalfPlane_firstInput

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_firstInput_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputFrame_firstInput_ne_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.firstInput_ne_outputPuncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.firstInput_ne_outputPuncture

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inverseCayley_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inverseCayley_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPoint_eq_firstInput_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPoint_eq_firstInput_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripExp_neg_log_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripExp_neg_log_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripExp_neg_log_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripExp_neg_log_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_of_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.chartCoordinate_of_W

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inputCapCoordinate_of_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inputCapCoordinate_of_W

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoordinate_of_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoordinate_of_W

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoordinate_outputPuncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outputCapCoordinate_outputPuncture

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_puncture_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_puncture_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_outputPuncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanes_outputPuncture

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exp_neg_two_pi_lt_exp_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exp_neg_two_pi_lt_exp_two_pi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzWc_lt_gzWa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzWc_lt_gzWa

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzWa_lt_gzC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzWa_lt_gzC

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzC_lt_gzWb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzC_lt_gzWb

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzWb_lt_gzWd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzWb_lt_gzWd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.neg_log_div_pi_le_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.neg_log_div_pi_le_neg_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.two_le_neg_log_div_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.two_le_neg_log_div_pi

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.neg_log_div_pi_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.neg_log_div_pi_mem_Ioo

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_eq_log_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_eq_log_sub

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_le_of_le_gzWc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_le_of_le_gzWc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_mem_of_side0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_mem_of_side0

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.two_le_gzDepth_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.two_le_gzDepth_of_input

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_mem_of_side1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_mem_of_side1

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_le_of_gzWd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_le_of_gzWd_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWa

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWb

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepth_gzWd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzIn_gzWa_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzIn_gzWa_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.one_le_gzIn_gzWb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.one_le_gzIn_gzWb

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOut_gzWc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOut_gzWc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.one_le_gzOut_gzWc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.one_le_gzOut_gzWc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOut_gzWd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOut_gzWd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOut_gzWd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOut_gzWd_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_outLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_outLeft

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_side0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_side0

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_input

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_side1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_side1

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_outRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzPlanesW_outRight


/-! ### `LoopFrames` -/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_strictMono

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzW_gzTau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzW_gzTau

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_gzW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_gzW

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.le_gzTau_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.le_gzTau_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.lt_gzTau_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.lt_gzTau_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_le_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTau_lt_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sin_pi_mul_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sin_pi_mul_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_of_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.clampIcc_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_comp_clampIcc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_comp_clampIcc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTc_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTc_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTc_lt_gzTa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTc_lt_gzTa

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTa_lt_gzTb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTa_lt_gzTb

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTb_lt_gzTd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTb_lt_gzTd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTd_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTd_lt_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzD_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzD_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzD_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzD_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzD_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzD_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzS_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzS_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzS_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzD_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzD_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzD_neg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzW_sub_gzC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzW_sub_gzC

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepthT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepthT_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzInT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzInT_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzS

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzD

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_gzOutT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_gzOutT

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_gzInT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_gzInT

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_gzDepthT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuousOn_gzDepthT

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mem_Ioo_of_mem_Icc_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mem_Ioo_of_mem_Icc_inner

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTc_lt_gzT1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTc_lt_gzT1

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzTa_lt_gzT1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzTa_lt_gzT1

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzT1_lt_gzTb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzT1_lt_gzTb

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzT1_lt_gzTd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzT1_lt_gzTd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzA0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzA0

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzB1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzB1

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzA2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzA2

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzB3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzB3

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzA4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzA4

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sin_gzTau_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sin_gzTau_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_gzTc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_gzTc

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_gzTd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzOutT_gzTd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzDepthT_gzTau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzDepthT_gzTau

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzInT_gzTau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzInT_gzTau

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frame_comp_frameInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frame_comp_frameInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frameInv_complexLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frameInv_complexLinear

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frameInv_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frameInv_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_map_frameInv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_map_frameInv_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_endMap_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_endMap_symm_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jComm_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jComm_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.map_clm_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.map_clm_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_complexLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_complexLinear

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzMono_complexLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzMono_complexLinear

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.map_gzMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.map_gzMono

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_out0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_out0

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_side0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_side0

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_input

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_side1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_side1

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_out1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_out1

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.point_eq_puncture_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.point_eq_puncture_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.map_gzFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.map_gzFrame


/-! ### `LoopMaslov` -/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.map_conjReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.map_conjReal

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.symm_I_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.symm_I_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_commute

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCFrame_restrictScalars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCFrame_restrictScalars

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCFrame_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzCFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzCFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_gzCFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.circlePlanes_gzCFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzMono_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzMono_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCMono_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCMono_mem

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzCFrame_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzCFrame_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_gzCMono_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_gzCMono_restrict

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_det

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_odd_iff_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_odd_iff_det

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_orientation

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_of_orientations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_even_iff_of_orientations


/-! ### `BasePath` -/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.isLagrangian_map_of_symplectic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.isLagrangian_map_of_symplectic

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPathRefl_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPathRefl_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPathRefl_frameInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPathRefl_frameInv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPathRefl_endMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPathRefl_endMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jRot_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jRot_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jRot_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jRot_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jRot_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jRot_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jRot_complexLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jRot_complexLinear

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jRot_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jRot_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jRot_symplectic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jRot_symplectic

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.jRot_neg_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.jRot_neg_pi_div_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.J_symplectic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.J_symplectic

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.isLagrangian_map_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.isLagrangian_map_J

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.map_jRot_neg_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.map_jRot_neg_pi_div_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.map_J_map_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.map_J_map_J

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_contDiff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_of_le

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_of_ge

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.baseFrame_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.basePathIn_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.basePathIn_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.basePathOut_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.basePathOut_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.basePathIn_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.basePathIn_plane

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA0_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA0_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA0_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA0_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA2_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA2_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA2_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA2_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA4_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA4_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzA4_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzA4_one

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzBaseAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_gzBaseAngle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzFrame_base

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_jRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.conjReal_jRot

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_base


/-! ### `ReversePath` -/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPathReverse_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPathReverse_frame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cMap_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cMap_comp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cMap_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.cMap_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.cMap_id

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capCFrame_toLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capCFrame_toLinearMap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capDet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capDet_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_cMap_frameInv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_cMap_frameInv_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_capCFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_capCFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capCFrame_eq_of_frame_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capCFrame_eq_of_frame_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_capPath_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_capPath_angle

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.norm_mul_exp_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.norm_mul_exp_of_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.gzLoop_maslovIndex_reverse
