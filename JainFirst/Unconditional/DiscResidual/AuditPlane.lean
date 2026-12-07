module

public import JainFirst.Unconditional.DiscResidual.Profile

/-!
# Audit of the plane analysis of the disc-face residual

Action `face-pregluing--disc-residual`. Every public theorem of `Coordinate.lean` (the derivatives of the
cutoff Cayley insertion on the strip) and of `Profile.lean` (the profile, its `L⁴` bound and the `StripLp`
packaging) depends only on the three standard axioms; the checks are enforced by `#guard_msgs`.
-/

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_sideSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_sideSign

/-- info: 'JainFirst.Unconditional.DiscResidual.sideLinear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideLinear_apply

/-- info: 'JainFirst.Unconditional.DiscResidual.sideLinear_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideLinear_one_zero

/-- info: 'JainFirst.Unconditional.DiscResidual.sideLinear_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideLinear_zero_one

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_sideLinear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_sideLinear_le

/-- info: 'JainFirst.Unconditional.DiscResidual.sideCoordinate_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideCoordinate_eq_add

/-- info: 'JainFirst.Unconditional.DiscResidual.hasFDerivAt_sideCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.hasFDerivAt_sideCoordinate

/-- info: 'JainFirst.Unconditional.DiscResidual.hasFDerivAt_cutoffCayley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.hasFDerivAt_cutoffCayley

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_cutoffCayley_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_cutoffCayley_apply

/-- info: 'JainFirst.Unconditional.DiscResidual.differentiableAt_cutoffCayley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.differentiableAt_cutoffCayley

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_cayleyFormula_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_cayleyFormula_le

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_cayleyDeriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_cayleyDeriv_le

/-- info: 'JainFirst.Unconditional.DiscResidual.discCoordinate_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.discCoordinate_eq_comp

/-- info: 'JainFirst.Unconditional.DiscResidual.hasFDerivAt_insertionCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.hasFDerivAt_insertionCutoff

/-- info: 'JainFirst.Unconditional.DiscResidual.sideCoordinate_denominator_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideCoordinate_denominator_ne_zero

/-- info: 'JainFirst.Unconditional.DiscResidual.hasFDerivAt_discCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.hasFDerivAt_discCoordinate

/-- info: 'JainFirst.Unconditional.DiscResidual.differentiableAt_discCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.differentiableAt_discCoordinate

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_apply

/-- info: 'JainFirst.Unconditional.DiscResidual.contDiffAt_cutoffCayley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contDiffAt_cutoffCayley

/-- info: 'JainFirst.Unconditional.DiscResidual.contDiffAt_discCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.contDiffAt_discCoordinate

/-- info: 'JainFirst.Unconditional.DiscResidual.insertionCutoff_eventuallyEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.insertionCutoff_eventuallyEq_one

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_insertionCutoff_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_insertionCutoff_core

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_core_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_core_apply

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_core_cauchyRiemann' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_core_cauchyRiemann

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_fderiv_discCoordinate_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_fderiv_discCoordinate_core

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_fderiv_discCoordinate_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_fderiv_discCoordinate_core_le

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_norm_fderiv_insertionCutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_norm_fderiv_insertionCutoff_le

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_fderiv_discCoordinate_transition_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_fderiv_discCoordinate_transition_bound

/-- info: 'JainFirst.Unconditional.DiscResidual.discCoordinate_eventuallyEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.discCoordinate_eventuallyEq_one

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_far

/-- info: 'JainFirst.Unconditional.DiscResidual.one_quarter_lt_norm_sideCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.one_quarter_lt_norm_sideCoordinate

/-- info: 'JainFirst.Unconditional.DiscResidual.discCoordinate_eventuallyEq_one_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.discCoordinate_eventuallyEq_one_of_far

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_insertionCutoff_of_one_quarter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_insertionCutoff_of_one_quarter_le

/-- info: 'JainFirst.Unconditional.DiscResidual.discCoordinate_eq_one_of_one_quarter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.discCoordinate_eq_one_of_one_quarter_le

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_of_one_quarter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_of_one_quarter_le

/-- info: 'JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_far_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.fderiv_discCoordinate_far_longitudinal

/-- info: 'JainFirst.Unconditional.DiscResidual.norm_discCoordinate_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.norm_discCoordinate_lt_one

/-- info: 'JainFirst.Unconditional.DiscResidual.openStrip_subset_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.openStrip_subset_closedStrip

/-- info: 'JainFirst.Unconditional.DiscResidual.abs_sub_sideTime_eq_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.abs_sub_sideTime_eq_im

/-- info: 'JainFirst.Unconditional.DiscResidual.sideCoordinate_im_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideCoordinate_im_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.sideCoordinate_im_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideCoordinate_im_pos

/-- info: 'JainFirst.Unconditional.DiscResidual.sideCoordinate_im_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideCoordinate_im_le_norm

/-- info: 'JainFirst.Unconditional.DiscResidual.abs_sub_sideTime_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.abs_sub_sideTime_le_norm

/-- info: 'JainFirst.Unconditional.DiscResidual.profile_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profile_of_lt

/-- info: 'JainFirst.Unconditional.DiscResidual.profile_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profile_of_le

/-- info: 'JainFirst.Unconditional.DiscResidual.profile_core_term_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profile_core_term_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.profile_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profile_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.le_profile_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.le_profile_of_lt

/-- info: 'JainFirst.Unconditional.DiscResidual.core_le_profile_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.core_le_profile_of_lt

/-- info: 'JainFirst.Unconditional.DiscResidual.profile_sideCoordinate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profile_sideCoordinate_nonneg

/-- info: 'JainFirst.Unconditional.DiscResidual.profile_sideCoordinate_eq_zero_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profile_sideCoordinate_eq_zero_of_far

/-- info: 'JainFirst.Unconditional.DiscResidual.measurable_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.measurable_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.measurable_profile_sideCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.measurable_profile_sideCoordinate

/-- info: 'JainFirst.Unconditional.DiscResidual.profile_core_pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profile_core_pow_four_le

/-- info: 'JainFirst.Unconditional.DiscResidual.sideCoordinate_re_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideCoordinate_re_sq

/-- info: 'JainFirst.Unconditional.DiscResidual.sideCoordinate_im_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.sideCoordinate_im_sq

/-- info: 'JainFirst.Unconditional.DiscResidual.ofReal_profile_pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.ofReal_profile_pow_four_le

/-- info: 'JainFirst.Unconditional.DiscResidual.measurableSet_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.measurableSet_openStrip

/-- info: 'JainFirst.Unconditional.DiscResidual.volume_restrict_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.volume_restrict_openStrip

/-- info: 'JainFirst.Unconditional.DiscResidual.lintegral_lorentz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.lintegral_lorentz

/-- info: 'JainFirst.Unconditional.DiscResidual.profileL4Const_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profileL4Const_pos

/-- info: 'JainFirst.Unconditional.DiscResidual.profileLpConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profileLpConst_pos

/-- info: 'JainFirst.Unconditional.DiscResidual.profileLpConst_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.profileLpConst_pow_four

/-- info: 'JainFirst.Unconditional.DiscResidual.lintegral_profile_pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.lintegral_profile_pow_four_le

/-- info: 'JainFirst.Unconditional.DiscResidual.ae_openStrip_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.ae_openStrip_of_forall

/-- info: 'JainFirst.Unconditional.DiscResidual.exp_mul_profile_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exp_mul_profile_le

/-- info: 'JainFirst.Unconditional.DiscResidual.lintegral_pow_four_le_of_le_weighted_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.lintegral_pow_four_le_of_le_weighted_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.lintegral_weighted_profile_pow_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.lintegral_weighted_profile_pow_four_le

/-- info: 'JainFirst.Unconditional.DiscResidual.lintegral_weighted_pow_four_le_of_le_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.lintegral_weighted_pow_four_le_of_le_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.eLpNorm_le_of_le_weighted_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.eLpNorm_le_of_le_weighted_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_stripLp_of_le_weighted_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.exists_stripLp_of_le_weighted_profile

/-- info: 'JainFirst.Unconditional.DiscResidual.tendsto_mul_sqrt_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tendsto_mul_sqrt_nhdsGT_zero

/-- info: 'JainFirst.Unconditional.DiscResidual.tendsto_ofReal_mul_sqrt_nhdsGT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscResidual.tendsto_ofReal_mul_sqrt_nhdsGT_zero
