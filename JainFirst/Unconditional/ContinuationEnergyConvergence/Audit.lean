module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact
public import JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage
public import JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer
public import JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature
public import JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison
public import JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison
public import JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic
public import JainFirst.Unconditional.ContinuationEnergyConvergence.Family
public import JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract
public import JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison
public import JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit
public import JainFirst.Unconditional.ContinuationEnergyConvergence.Paper
public import JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue
public import JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound
public import JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy
public import JainFirst.Unconditional.ContinuationEnergyConvergence.Readout
public import JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies
public import JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral
public import JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2
public import JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2
import all JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact
import all JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage
import all JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer
import all JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature
import all JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison
import all JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison
import all JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic
import all JainFirst.Unconditional.ContinuationEnergyConvergence.Family
import all JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract
import all JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison
import all JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit
import all JainFirst.Unconditional.ContinuationEnergyConvergence.Paper
import all JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue
import all JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound
import all JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy
import all JainFirst.Unconditional.ContinuationEnergyConvergence.Readout
import all JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies
import all JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral
import all JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2
import all JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2
import Lean

/-! Exhaustive actual-origin, full-public-type, definition-body and recursive Std3
audit for the current candidate scope. Every implementation declaration, including
private/generated declarations, is enumerated by actual module owner. The full
blueprint action remains open until the original-contract review is satisfied. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.Family,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.Paper,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.Readout,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergenceFromEquation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.negativeFamilyEnergyConvergence_from_equation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergenceFromEquation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.positiveFamilyEnergyConvergence_from_equation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergenceFromEquation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.compactEnergyConvergence_from_equation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergenceFromEquation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.movingEnergyConvergence_from_equation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergenceFromEquation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.paperEnergyConvergence_from_equation, `JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_eq_boundedLength, `JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_ambientTameBilinear_controls, `JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.aestronglyMeasurable_ambientTameBilinear, `JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.fixedReadoutImage, `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.isCompact_fixedReadoutImage, `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.range_incl_tubeMap_subset_fixedReadoutImage, `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.range_incl_centre_subset_fixedReadoutImage, `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_uniform_framed_compact_image, `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.curvature_tendstoUniformlyOn, `JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.curvature_integral_tendsto_of_uniformOn, `JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.curvature_integral_tendsto_of_locallyUniform, `JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.abs_bilinear_apply_le, `JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.abs_quadratic_sub_le, `JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integral_norm_mul_le_sqrt, `JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integrable_quadratic_of_bound, `JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integral_quadratic_difference_bound, `JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_integral_quadratic_difference, `JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_tameDensity_integral_difference, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.continuationDensity_eq_tameDensity, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_of_complexStructure, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_of_germ, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_continuousOn, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.twoFormBilinear, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.twoFormBilinear_apply, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.continuous_twoFormBilinear, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_apply, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.continuousOn_ambientTameBilinear, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_apply_inclusion, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_ambient, `JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.negativeFamilyEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.Family, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.positiveFamilyEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.Family, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.framed_tameEnergy_difference_tendsto, `JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.framed_tameEnergy_difference_tendsto_of_exactEnds, `JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.framed_continuationEnergy_sub_tameEnergy_tendsto, `JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_on_neck_tail_of_forall_sequences, `JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_on_neck_tail_comp_sequence, `JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.paperEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.retainedPaperEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.ambientLongitudinalQuadratic, `JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.ambient_longitudinal_eq_chart_derivative, `JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_ambient_quadratic_chart_bound, `JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_negative_preglue_quadratic_exp, `JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_positive_preglue_quadratic_exp, `JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.continuationStructure_eq_boundedLength, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_uniform_tame_tangent_domination, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integrable_tameDensity_of_longitudinal_memLp, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_uniform_longitudinal_integral_domination, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_eventually_longitudinal_square_integral_bound, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_of_translation_germ, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear_ofStripData_clock, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity_eq_autonomousAmbient, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.negative_preglue_tame_energy_tendsto, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.positive_preglue_tame_energy_tendsto, `JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.readout_velocity_error_le, `JainFirst.Unconditional.ContinuationEnergyConvergence.Readout, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_framed_velocity_error_bound, `JainFirst.Unconditional.ContinuationEnergyConvergence.Readout, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.compactEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.movingEnergyConvergence, `JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.leftTruncation, `JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.rightTruncation, `JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integral_leftTruncation_tendsto, `JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integral_rightTruncation_tendsto, `JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integrable_of_moving_splice, `JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integral_tendsto_of_moving_splice, `JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.velocityErrorSq, `JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2, "definition"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.velocityErrorSq_aestronglyMeasurable, `JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_integrated_velocity_error_bound, `JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_integrated_velocity_error_zero, `JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.lpNorm_smul_four_four_two, `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.integral_sq_norm_eq_lpNorm_sq, `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.inverseWeight_memLp_four, `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.unweightedStripJet_lpNorm_le, `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.exists_unweightedStripJet_lpNorm_le, `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_unweightedStripJet_lpNorm_zero, `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2, "theorem"),
    (`JainFirst.Unconditional.ContinuationEnergyConvergence.tendsto_unweightedStripJet_sq_zero, `JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2, "theorem")]
  unless owners.size == 20 && required.size == 91 do
    throwError "Continuation energy-convergence implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergenceFromEquation,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergenceFromEquation,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergenceFromEquation,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergenceFromEquation,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergenceFromEquation,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.fixedReadoutImage,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.tameDensity,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.twoFormBilinear,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.ambientTameBilinear,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.NegativeFamilyEnergyConvergence,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.PositiveFamilyEnergyConvergence,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.PaperEnergyConvergence,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.ambientLongitudinalQuadratic,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.CompactEnergyConvergence,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.MovingEnergyConvergence,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.leftTruncation,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.rightTruncation,
    `JainFirst.Unconditional.ContinuationEnergyConvergence.velocityErrorSq]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation energy-convergence contract definition is absent from required inventory: {contractName}"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate continuation-energy-convergence implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-energy-convergence implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-energy-convergence owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-energy-convergence owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-energy-convergence owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationEnergyConvergence." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-energy-convergence source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-energy-convergence required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-energy-convergence head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-energy-convergence public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-energy-convergence public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-energy-convergence head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-energy-convergence head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-energy-convergence head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-energy-convergence head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-energy-convergence head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete continuation-energy-convergence public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_ENERGY_CONVERGENCE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation energy-convergence contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation energy-convergence contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation finite-energy contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_ENERGY_CONVERGENCE_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Continuation-energy-convergence actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-energy-convergence actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-energy-convergence axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_ENERGY_CONVERGENCE_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_ENERGY_CONVERGENCE_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_ENERGY_CONVERGENCE_TOTAL {summary.compress}"
