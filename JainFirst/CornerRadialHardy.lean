module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-! The fourth-power Hardy estimate at a boundary point of a convex planar region. -/

public noncomputable section

open Complex Filter Function MeasureTheory Module Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def radialAffine (a : ℂ) (t : ℝ) (z : ℂ) : ℂ := a + t • (z - a)

private theorem hasFDerivAt_radialAffine (a z : ℂ) (t : ℝ) :
    HasFDerivAt (radialAffine a t) (t • ContinuousLinearMap.id ℝ ℂ) z :=
  (((hasFDerivAt_id z).sub_const a).const_smul t).const_add a

private theorem radialAffine_mapsTo {S : Set ℂ} (hS : Convex ℝ S) {a : ℂ} (ha : a ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MapsTo (radialAffine a t) S S := by
  intro z hz
  have h := hS ha hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  convert h using 1
  rw [radialAffine, smul_sub, sub_smul, one_smul]
  abel

private theorem norm_div_dist_le_integral_fderiv (a z : ℂ) {f : ℂ → E}
    (hf : ContDiff ℝ 1 f) (hfa : f a = 0) :
    ‖f z‖ / ‖z - a‖ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (radialAffine a t z)‖ := by
  let x (t : ℝ) := radialAffine a t z
  let v (t : ℝ) := fderiv ℝ f (x t) (z - a)
  let g (t : ℝ) := ‖fderiv ℝ f (x t)‖
  have hxc : Continuous x := by unfold x radialAffine; fun_prop
  have hD := hf.continuous_fderiv one_ne_zero
  have hvc : Continuous v := (hD.comp hxc).clm_apply continuous_const
  have hgc : Continuous g := (hD.comp hxc).norm
  have hxd (t : ℝ) : HasDerivAt x (z - a) t := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (z - a)
    have hL : HasDerivAt L (L 1) t := L.hasFDerivAt.hasDerivAt
    simpa [x, radialAffine, L] using hL.const_add a
  have hd (t : ℝ) : HasDerivAt (f ∘ x) (v t) t :=
    ((hf.differentiable one_ne_zero (x t)).hasFDerivAt).comp_hasDerivAt t (hxd t)
  have hValue : (∫ t in (0 : ℝ)..1, v t) = f z := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hd t) (hvc.intervalIntegrable (0 : ℝ) 1)
    simpa [x, radialAffine, hfa] using h
  have hInt : ‖f z‖ ≤ (∫ t in (0 : ℝ)..1, g t) * ‖z - a‖ := by
    calc
      ‖f z‖ = ‖∫ t in (0 : ℝ)..1, v t‖ := congrArg norm hValue.symm
      _ ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, g t * ‖z - a‖ := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (hvc.norm.intervalIntegrable _ _) ((hgc.mul continuous_const).intervalIntegrable _ _)
        intro t _
        exact (fderiv ℝ f (x t)).le_opNorm (z - a)
      _ = _ := intervalIntegral.integral_mul_const ‖z - a‖ g
  by_cases hz : z = a
  · subst z
    simp only [hfa, norm_zero, zero_div]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact (div_le_iff₀ hpos).2 hInt

private theorem lintegral_radialAffine_pow_le
    {S : Set ℂ} (hS : MeasurableSet S) (hConv : Convex ℝ S) {a : ℂ} (ha : a ∈ S)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in S, g (radialAffine a t z) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) * ((∫⁻ z in S, g z ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
  have hMeas : Measurable (radialAffine a t) := by unfold radialAffine; fun_prop
  have hj : |(t • ContinuousLinearMap.id ℝ ℂ).det| = t ^ 2 := by
    change |(t • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).det| = _
    rw [LinearMap.det_smul, LinearMap.det_id,
      Complex.finrank_real_complex, mul_one, abs_of_nonneg (sq_nonneg t)]
  have hInj : Injective (radialAffine a t) := by
    intro z w he
    exact sub_left_inj.mp ((smul_right_injective (M := ℂ) ht.1.ne')
      (add_left_cancel he))
  have h :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ)) hS
      (fun z _ ↦ (hasFDerivAt_radialAffine a z t).hasFDerivWithinAt) hInj.injOn
      (fun z ↦ g z ^ (4 : ℝ))
  simp_rw [hj] at h
  have hGM : Measurable (fun z : ℂ ↦ g (radialAffine a t z) ^ (4 : ℝ)) :=
    (hg.comp hMeas).pow_const _
  rw [lintegral_const_mul _ hGM] at h
  have hSub : radialAffine a t '' S ⊆ S :=
    (radialAffine_mapsTo hConv ha ⟨ht.1.le, ht.2⟩).image_subset
  have hLe := h.symm.trans_le
    (lintegral_mono_set (f := fun z ↦ g z ^ (4 : ℝ)) hSub)
  let c := ENNReal.ofReal (t ^ 2)
  have hc₀ : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos ht.1)
  have hcTop : c ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hB : (∫⁻ z in S, g (radialAffine a t z) ^ (4 : ℝ)) ≤
      c⁻¹ * ∫⁻ z in S, g z ^ (4 : ℝ) := by
    calc
      _ = c⁻¹ * (c * ∫⁻ z in S, g (radialAffine a t z) ^ (4 : ℝ)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hcTop, one_mul]
      _ ≤ _ := by gcongr
  have hScale : c⁻¹ ^ (1 / 4 : ℝ) = ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) := by
    dsimp only [c]
    rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht.1),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (sq_nonneg t)) (by norm_num)]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, ← Real.rpow_mul ht.1.le]
    norm_num
  exact (ENNReal.rpow_le_rpow hB (by norm_num : 0 ≤ (1 / 4 : ℝ))).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hScale])

/-- For the compactified four-jet at a puncture, division by its distance is
bounded by the ordinary derivative whenever the continuous value vanishes there. -/
theorem eLpNorm_cornerRadial_div_le
    {S : Set ℂ} (hS : MeasurableSet S) (hConv : Convex ℝ S) {a : ℂ} (ha : a ∈ S)
    {f : ℂ → E} (hf : ContDiff ℝ 1 f) (hfa : f a = 0) :
    eLpNorm (fun z ↦ ‖f z‖ / ‖z - a‖) 4 ((volume : Measure ℂ).restrict S) ≤
      2 * eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 ((volume : Measure ℂ).restrict S) := by
  let μ := (volume : Measure ℂ).restrict S
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let g (z : ℂ) := ‖fderiv ℝ f z‖ₑ
  let H (z : ℂ) (t : ℝ) := g (radialAffine a t z)
  have hD := hf.continuous_fderiv one_ne_zero
  have hg : Measurable g := hD.eNorm.measurable
  have hH : Measurable (uncurry H) := hg.comp (by unfold radialAffine; fun_prop)
  have hV : AEStronglyMeasurable (fun z ↦ ‖f z‖ / ‖z - a‖) μ :=
    (hf.continuous.norm.measurable.div (by fun_prop)).aestronglyMeasurable
  have hG : AEStronglyMeasurable (fun z ↦ ‖fderiv ℝ f z‖) μ := hD.norm.aestronglyMeasurable
  have hPoint (z : ℂ) : ‖‖f z‖ / ‖z - a‖‖ₑ ≤ ∫⁻ t, H z t ∂ν := by
    have hInt : Integrable (fun t ↦ ‖fderiv ℝ f (radialAffine a t z)‖) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((hD.norm.comp (by unfold radialAffine; fun_prop)).intervalIntegrable 0 1)
    have hNN (t : ℝ) : 0 ≤ ‖fderiv ℝ f (radialAffine a t z)‖ := norm_nonneg _
    rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    apply (ENNReal.ofReal_le_ofReal (norm_div_dist_le_integral_fderiv a z hf hfa)).trans_eq
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNN)]
    exact lintegral_congr fun _ ↦ ofReal_norm _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hV,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hG]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [eNorm_norm]
  calc
    _ ≤ (∫⁻ z, (∫⁻ t, H z t ∂ν) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (hPoint z) (by norm_num))
        (by norm_num)
    _ ≤ ∫⁻ t, (∫⁻ z, H z t ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) ∂ν :=
      TauCeti.lintegral_Lp_lintegral_le hH.aemeasurable (by norm_num)
    _ ≤ ∫⁻ t, ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) *
        ((∫⁻ z, g z ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      exact lintegral_radialAffine_pow_le hS hConv ha ht hg
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop : Measurable fun t : ℝ ↦
        ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)))]
      simp only [ν, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) zero_le_one]
      norm_num [g]

end JainFirst.CornerCap
