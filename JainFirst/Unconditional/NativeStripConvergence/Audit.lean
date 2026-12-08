module

public import JainFirst.Unconditional.NativeStripConvergence.Main
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Unconditional.NativeStripConvergence.Applications

/-! # Axiom checks for the lane `native_strip_convergence`

Blueprint action `collar-coverage--native-strip-convergence`. Every public declaration registered by the
modules `GaugeData`, `Mobius`, `Transfer`, `HalfPlane`, `Centres`, `Main`, `SphereCharts`, `Applications` (Agent G)
and `ReparamRelation`, `ReparamConvergence`, `Reparametrization` (Agent R) of
`JainFirst.Unconditional.NativeStripConvergence` (including structure projections and recursors)
depends at most on `propext`, `Classical.choice` and `Quot.sound`. Compiler-generated auxiliary
declarations (`match_`, `eq_` lemmas), which the auxiliary-declaration linter rejects as
`#print axioms` targets, are not listed; the declarations using them are. Private declarations are not
listed either; the exhaustive scan in `AuditScan` covers every constant of these modules. -/

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Applications` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.globalTrine_ne_globalEquators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.globalTrine_ne_globalEquators

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_sphereProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_trineProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_trineProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ne_of_branes_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ne_of_branes_ne

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ne_of_stage_branes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ne_of_stage_branes

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ne_of_trine_branes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ne_of_trine_branes

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_sphereProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_trineProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_trineProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.vertexConstraint_ne_edgeStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.vertexConstraint_ne_edgeStage

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Centres` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.allChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.allChart_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_centres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_centres

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.level_nearIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.level_nearIdentity

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.level_punctures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.level_punctures

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.level_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.level_tendstoUniformlyOn

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.natural_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.natural_ends

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.sideLabels_injective_of_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.sideLabels_injective_of_ne

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendsto_centre_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendsto_centre_sub

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendsto_levelMatrix_inv_zero_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendsto_levelMatrix_inv_zero_infty

/-! ### `JainFirst.Unconditional.NativeStripConvergence.GaugeData` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGaugeData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGaugeData

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.casesOn

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.classEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.classEq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.collapseDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.collapseDown

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.collapseUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.collapseUp

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.domain

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.energy

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.external' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.external

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.map

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.mk

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.rec

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.recOn

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ChainGauges.side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ChainGauges.side

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.chainGaugeData_of_parametrizedConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.chainGaugeData_of_parametrizedConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.chain_endPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.chain_endPoint_one

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.chain_endPoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.chain_endPoint_zero

/-! ### `JainFirst.Unconditional.NativeStripConvergence.HalfPlane` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.continuousOn_upperRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.continuousOn_upperRead

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.continuous_stripExp_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.continuous_stripExp_complex

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.eventually_interior_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.eventually_interior_value

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.eventually_side_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.eventually_side_value

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_stripExp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_stripExp_eq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.gaugeGL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.gaugeGL

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.gaugeGL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.gaugeGL_apply

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.gaugeGL_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.gaugeGL_symm_apply

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.levelMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.levelMatrix

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.levelMatrix_inv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.levelMatrix_inv_smul

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.levelMatrix_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.levelMatrix_smul

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.side_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.side_ne_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.side_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.side_upper

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripExp_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripExp_ne_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripExp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripExp_one

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripExp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripExp_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendsto_levelMatrix_inv_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendsto_levelMatrix_inv_infty

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendsto_levelMatrix_inv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendsto_levelMatrix_inv_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.upperGL_smul_coe_of_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.upperGL_smul_coe_of_im_nonneg

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.upperGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.upperGauge

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.upperGauge_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.upperGauge_apply

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.upperRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.upperRead

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.upperRead_mem_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.upperRead_mem_surface

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.upperRead_stripExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.upperRead_stripExp

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Main` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_centres_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_centres_of_fullConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_centres_of_fullConverges_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_centres_of_fullConverges_of_ne

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_fullConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_fullConverges_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.moduliBrokenConverges_of_fullConverges_of_ne

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripBrokenConverges_of_fullConverges_of_ne

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.stripPoint_unaryConfigurationStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.stripPoint_unaryConfigurationStrip

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Mobius` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.eq_scalar_of_fixes_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.eq_scalar_of_fixes_three

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.eventually_norm_gt_of_tendsto_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.eventually_norm_gt_of_tendsto_infty

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_conj_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_conj_eq_mul

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_entry_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_entry_ne_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_nearIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_nearIdentity

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_real_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_real_matrix

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.nearId_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.nearId_im_nonneg

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.normalForm_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.normalForm_det_ne_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.not_far_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.not_far_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.real_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.real_det_ne_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.real_det_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.real_det_pos

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.real_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.real_ratio

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.smul_coe_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.smul_coe_normalForm

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.smul_coe_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.smul_coe_real

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.smul_infty_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.smul_infty_normalForm

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.smul_infty_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.smul_infty_real

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_nearId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_nearId

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendsto_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendsto_of_coe

/-! ### `JainFirst.Unconditional.NativeStripConvergence.ReparamConvergence` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ObsConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ObsConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.mem_buildingLocus_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.mem_buildingLocus_iff

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.affine_of_allChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.affine_of_allChart

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.collapse_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.collapse_transport

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.obsConverges_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.obsConverges_of_fullConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.obsConverges_of_parametrizedConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.obsConverges_of_parametrizedConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.obsConverges_of_reparamData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.obsConverges_of_reparamData

/-! ### `JainFirst.Unconditional.NativeStripConvergence.ReparamRelation` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.casesOn

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.class_eq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.ctorIdx

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.edge

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.endPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.endPoint

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.ends

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.energy

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.link

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.map

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.inj

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.injEq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.noConfusion

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.noConfusion

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.noConfusionType

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.rec

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.recOn

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.refl

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.reparam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.reparam

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.side

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.source

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.symm

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.trans

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex_parent

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex_succ

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.ReparamData.vertex_zero

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.endPoint_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.endPoint_eq_none_iff

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.infty_not_mem_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.infty_not_mem_side

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.linkMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.linkMap

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.linkMap_breaking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.linkMap_breaking

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.linkMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.linkMap_comp

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.linkMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.linkMap_id

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.linkMap_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.linkMap_node

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.nonempty_reparamData_of_buildingReparametrizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.nonempty_reparamData_of_buildingReparametrizes

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.nonempty_reparamData_of_eqvGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.nonempty_reparamData_of_eqvGen

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.nonempty_reparamData_of_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.nonempty_reparamData_of_mk_eq

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.sphereAutomorphism_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.sphereAutomorphism_injective

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Reparametrization` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.chainGaugeData_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.chainGaugeData_of_fullConverges

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.chainGaugeData_of_obsConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.chainGaugeData_of_obsConverges

/-! ### `JainFirst.Unconditional.NativeStripConvergence.SphereCharts` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.TwoPointCharts.pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.TwoPointCharts.pi

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.TwoPointCharts.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.TwoPointCharts.prod

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.compactSpace_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.compactSpace_sphereProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.compactSpace_trineProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.compactSpace_trineProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.exists_unitSphere_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.exists_unitSphere_ne

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.mem_chartAt_source_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.mem_chartAt_source_unitSphere

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.twoPointCharts_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.twoPointCharts_sphereProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.twoPointCharts_trineProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.twoPointCharts_trineProduct

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.twoPointCharts_unitSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.twoPointCharts_unitSphere

/-! ### `JainFirst.Unconditional.NativeStripConvergence.Transfer` -/

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.TwoPointCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.TwoPointCharts

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_comp_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_comp_near

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_of_chartwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendstoUniformlyOn_of_chartwise

/-- info: 'JainFirst.Unconditional.NativeStripConvergence.tendsto_of_collapses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeStripConvergence.tendsto_of_collapses
