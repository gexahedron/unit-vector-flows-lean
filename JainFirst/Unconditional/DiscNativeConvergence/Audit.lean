module

public import JainFirst.Unconditional.DiscNativeConvergence.Carriers

/-! # Axiom checks for the lane `disc_native_convergence`

Blueprint action `collar-coverage--disc-native-convergence`. Every public declaration of the modules of
`JainFirst.Unconditional.DiscNativeConvergence` (`MobiusDisc`, `Transport`, `Coordinates`, `Gauges`, `Root`,
`Disc`, `Reading`, `Main`, `Families`, `Carriers`), structure fields included, depends at most on `propext`,
`Classical.choice` and `Quot.sound`. Private and compiler-generated declarations are covered by the exhaustive
scan `AuditScan`. -/

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.MobiusDisc` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.smul_coe_normalForm₁₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.smul_coe_normalForm₁₁

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.smul_infty_normalForm₁₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.smul_infty_normalForm₁₁

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.normalForm₁₁_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.normalForm₁₁_det_ne_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.abs_sub_mul_le_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.abs_sub_mul_le_of_far

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.tendsto_sub_mul_of_inv_tendsto_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.tendsto_sub_mul_of_inv_tendsto_infty

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.exists_discNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.exists_discNormalForm

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_one_one

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_one_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_two_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_two_one

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_one_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_one_half

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.not_far_zero_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.not_far_zero_shift

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Transport` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.eventually_mapsTo_of_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.eventually_mapsTo_of_tendstoUniformlyOn

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.tendstoUniformlyOn_jets_moving_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.tendstoUniformlyOn_jets_moving_read

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.tendstoUniformlyOn_moving_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.tendstoUniformlyOn_moving_read

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Coordinates` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_re_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_re_im

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiff_stripExp_re_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiff_stripExp_re_im

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiffAt_div'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiffAt_div'

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_re_im_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_re_im_im_nonneg

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.upperGauge_ne_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.upperGauge_ne_infty

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiffAt_upperRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiffAt_upperRead

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.upperRead_mem_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.upperRead_mem_closedDisc

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.nearId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.nearId

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.shiftedExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.shiftedExp

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.rootRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.rootRead

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.rootWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.rootWindow

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiff_shiftedExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiff_shiftedExp

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.isOpen_rootWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.isOpen_rootWindow

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.shiftedExp_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.shiftedExp_im_nonneg

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.nearId_im_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.nearId_im_nonneg'

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiffAt_nearId_shiftedExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiffAt_nearId_shiftedExp

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiffOn_rootRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiffOn_rootRead

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.rootRead_mem_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.rootRead_mem_closedDisc

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.mem_rootWindow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.mem_rootWindow_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.rootRead_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.rootRead_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.expSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.expSlope

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.expSlope_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.expSlope_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.mul_expSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.mul_expSlope

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiff_expSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiff_expSlope

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discX

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.mul_discX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.mul_discX

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discX_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discX_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiff_discX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiff_discX

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.im_discX_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.im_discX_nonneg

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discXi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discXi

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.im_discXi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.im_discXi

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.im_discXi_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.im_discXi_nonneg

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discXi_nearForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discXi_nearForm

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discRead

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discWindow

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.isOpen_discWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.isOpen_discWindow

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discWindow_denom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discWindow_denom

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.contDiffOn_discRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.contDiffOn_discRead

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discRead_mem_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discRead_mem_closedDisc

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.mem_discWindow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.mem_discWindow_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discRead_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discRead_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discRead_zero_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discRead_zero_ne_one

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Gauges` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceRef

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceBuildingAt_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceBuildingAt_eq_mk

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceFlag

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.rootOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.rootOpen

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.isOpen_rootOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.isOpen_rootOpen

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.rootLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.rootLimit

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discLimit

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.gauged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.gauged

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.rootJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.rootJets

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.discJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.discJets

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.rootLanding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.rootLanding

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.discLanding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.discLanding

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.rootSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.rootSide

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.discSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.discSide

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.collapseRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.collapseRoot

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.collapseDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.collapseDisc

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.ends

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.FaceGaugeData.energy

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.smoothBuildingLocus_faceRef_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.smoothBuildingLocus_faceRef_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.smoothBuildingLocus_faceRef_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.smoothBuildingLocus_faceRef_one

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceGaugeData_of_obsConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceGaugeData_of_obsConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceGaugeData_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceGaugeData_of_fullConverges

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Root` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.boundaryTime_mem_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.boundaryTime_mem_closedStrip

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.chart_ne_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.chart_ne_flag

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.chart_mem_rootLocus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.chart_mem_rootLocus

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.eventually_root_side_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.eventually_root_side_value

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.eventually_root_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.eventually_root_value

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.mem_closedStrip_of_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.mem_closedStrip_of_time

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.root_natural_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.root_natural_ends

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.root_nearIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.root_nearIdentity

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Disc` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.shiftGL_inv_smul_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.shiftGL_inv_smul_coe

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.nearId_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.nearId_inv_smul

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.cayley_real_mem_discBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.cayley_real_mem_discBoundary

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.cayley_real_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.cayley_real_ne_one

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discMatrix

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.discMatrix_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.discMatrix_smul

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.levelMatrix_inv_mul_discMatrix_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.levelMatrix_inv_mul_discMatrix_smul

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.sideKappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.sideKappa

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.sideKappa_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.sideKappa_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.abs_sideKappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.abs_sideKappa

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.sideKappa_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.sideKappa_ne_zero

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_zero_sideTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_zero_sideTime

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.sideTime_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.sideTime_cases

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.upperGL_inv_smul_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.upperGL_inv_smul_flag

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.relMatrix_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.relMatrix_inv_smul

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.tendsto_nearId_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.tendsto_nearId_inv_smul

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.disc_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.disc_normalForm

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Reading` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.HalfPlaneJetConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.HalfPlaneJetConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.sideNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.sideNode

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.eq_sideNode_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.eq_sideNode_of

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.norm_stripExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.norm_stripExp

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_shift

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripExp_rescaledPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripExp_rescaledPoint

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.root_read_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.root_read_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.sideKappa_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.sideKappa_mul_self

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.disc_read_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.disc_read_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.gauged_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.gauged_contMDiffOn

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.tendstoUniformlyOn_of_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.tendstoUniformlyOn_of_jets

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Main` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.node

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.scale

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.scale_pos

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.scale_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.scale_tendsto

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.root

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.disc_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.disc_conv

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.energy

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.StripDiscConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.StripDiscConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.norm_shiftedExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.norm_shiftedExp

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.eventually_root_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.eventually_root_window

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.eventually_disc_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.eventually_disc_window

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.rescaledPoint_mem_closedStrip'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.rescaledPoint_mem_closedStrip'

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.sideKappa_mul_eq_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.sideKappa_mul_eq_abs

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceDiscRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceDiscRead

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceDiscRead_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceDiscRead_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripDiscConverges_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripDiscConverges_of_fullConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.nativeDiscReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.nativeDiscReading

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Families` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceRepOut_area_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceRepOut_area_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceUpper_eq_stationaryBubbleSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceUpper_eq_stationaryBubbleSide

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceDiscRead_eq_stationaryBubbleDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceDiscRead_eq_stationaryBubbleDisc

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripDiscConverges_stationaryBubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripDiscConverges_stationaryBubble

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stage_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stage_area

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stage_stripDiscConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stage_stripDiscConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.base_stripDiscConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.base_stripDiscConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageDiscReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageDiscReading

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trine_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trine_area

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trine_stripDiscConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trine_stripDiscConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineDiscReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineDiscReading

/-! ### `JainFirst.Unconditional.DiscNativeConvergence.Carriers` -/

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stripDiscConverges_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stripDiscConverges_congr

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.faceOfData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.faceOfData

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stage_lowerFibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stage_lowerFibre_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stage_upperFibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stage_upperFibre_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierSummand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierSummand

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierBubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierBubble

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.exists_stageCarrierFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.exists_stageCarrierFace

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_side

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_mark

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_disc

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_preglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierFace_preglue

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrier_stripDiscConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrier_stripDiscConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.stageCarrierDiscReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.stageCarrierDiscReading

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trine_lowerFibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trine_lowerFibre_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trine_upperFibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trine_upperFibre_eq

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierSummand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierSummand

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierBubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierBubble

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.exists_trineCarrierFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.exists_trineCarrierFace

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_side

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_mark

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_disc

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_preglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierFace_preglue

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrier_stripDiscConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrier_stripDiscConverges

/-- info: 'JainFirst.Unconditional.DiscNativeConvergence.trineCarrierDiscReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNativeConvergence.trineCarrierDiscReading
