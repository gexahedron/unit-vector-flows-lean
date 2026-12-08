module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalCancellation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckDualBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! One explicit longitudinal function for the actual supported test:
it has zero endpoint values, a unit first-jet bound, and a positive
integral independent of the neck length. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Interval

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false

def discNeckProbeBump (s : ℝ) : ℝ := s * (1-s)

theorem discNeckProbeBump_contDiff : ContDiff ℝ 1 discNeckProbeBump :=
  contDiff_id.mul (contDiff_const.sub contDiff_id)

@[simp] theorem discNeckProbeBump_zero : discNeckProbeBump 0 = 0 := by simp [discNeckProbeBump]
@[simp] theorem discNeckProbeBump_one : discNeckProbeBump 1 = 0 := by simp [discNeckProbeBump]

theorem discNeckProbeBump_norm_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖discNeckProbeBump s‖ ≤ 1 := by
  rw [discNeckProbeBump,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))]
  exact (mul_le_of_le_one_right hs.1.le (by linarith [hs.1])).trans hs.2.le

theorem discNeckProbeBump_deriv_norm_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖deriv discNeckProbeBump s‖ ≤ 1 := by
  have hD : HasDerivAt discNeckProbeBump (1-2*s) s := by
    change HasDerivAt (fun x : ℝ ↦ x * (1-x)) (1-2*s) s
    have hId : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    have hSub : HasDerivAt (fun x : ℝ ↦ 1-x) (-1) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub hId using 1
      norm_num
    convert hId.mul hSub using 1
    ring
  rw [hD.deriv,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hs.1,hs.2]

theorem discNeckProbeBump_integral :
    (∫ q in discNeckLogRectangle, discNeckProbeBump q.1) = Real.pi / 6 := by
  rw [← discNeckLogRectangle_restricted_measure]
  have hI : Integrable (fun q : ℝ × ℝ ↦ discNeckProbeBump q.1)
      (((volume : Measure ℝ).restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 Real.pi))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    have hF : Continuous (fun q : ℝ × ℝ ↦ discNeckProbeBump q.1) :=
      discNeckProbeBump_contDiff.continuous.comp continuous_fst
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_prod _ hI]
  simp only [setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal Real.pi_pos.le,smul_eq_mul]
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one]
  have hEq : discNeckProbeBump = fun s : ℝ ↦ s - s^2 := by
    funext s
    unfold discNeckProbeBump
    ring
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 := continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  have hSub : (∫ x : ℝ in 0..1, x - x^2) =
      (∫ x : ℝ in 0..1, x) - (∫ x : ℝ in 0..1, x^2) := intervalIntegral.integral_sub h1 h2
  rw [hEq,hSub,_root_.integral_id,_root_.integral_pow]
  ring

section AbstractRightInverse

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The actual coercivity requirement seen by a normalized forcing.
It applies even if the derivative has large (nontrivial) kernel. -/
theorem discNeck_no_bounded_inverse_of_native_L4_test
    (D : X →L[ℝ] Y) (ℓ : Y →L[ℝ] ℝ) (g : Y)
    {R C D₀ c e M : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (he : 0 ≤ e) (hM : 0 ≤ M)
    (hForce : c * R ≤ ‖ℓ g‖)
    (hSize : ‖g‖ ≤ D₀ * (4 * Real.pi * R) ^ ((1 : ℝ)/4))
    (hRes : ‖ℓ.comp D‖ ≤ C * e * (4 * Real.pi * R) ^ ((3 : ℝ)/4))
    (hSmall : 4 * Real.pi * (C * D₀ * e * M) < c) :
    ¬ ∃ Q : Y →L[ℝ] X, D.comp Q = ContinuousLinearMap.id ℝ Y ∧ ‖Q‖ ≤ M := by
  rintro ⟨Q,hQ,hQN⟩
  have hCLM : ‖ℓ‖ ≤ (C * e * (4 * Real.pi * R) ^ ((3 : ℝ)/4)) * M :=
    (norm_rightInverse_dual_probe D Q hQ ℓ).trans
      (mul_le_mul hRes hQN (norm_nonneg _) (by positivity))
  have hCost := hForce.trans ((ℓ.le_opNorm g).trans
    (mul_le_mul hCLM hSize (norm_nonneg _) (by positivity)))
  have hP : (4 * Real.pi * R) ^ ((3 : ℝ)/4) * (4 * Real.pi * R) ^ ((1 : ℝ)/4) =
      4 * Real.pi * R := by
    rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi * R),
      show (3 : ℝ)/4 + 1/4 = 1 by norm_num,Real.rpow_one]
  have hRewrite : (C * e * (4 * Real.pi * R) ^ ((3 : ℝ)/4) * M) *
      (D₀ * (4 * Real.pi * R) ^ ((1 : ℝ)/4)) =
        (4 * Real.pi * (C * D₀ * e * M)) * R := by
    calc
      _ = (C * D₀ * e * M) *
          ((4 * Real.pi * R) ^ ((3 : ℝ)/4) * (4 * Real.pi * R) ^ ((1 : ℝ)/4)) := by ring
      _ = _ := by rw [hP]; ring
  rw [hRewrite] at hCost
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hSmall hR)) hCost

end AbstractRightInverse

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckProbeBump_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckProbeBump_integral

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeck_no_bounded_inverse_of_native_L4_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeck_no_bounded_inverse_of_native_L4_test
