module

public import TauCeti.Analysis.Fourier.Uniqueness
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Real modal coefficients determine an integrable complex transverse slice. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local notation "I₀" => Ioo (0 : ℝ) 1
local notation "ν" => (volume.restrict I₀ : Measure ℝ)

/-- The real coefficient against the transverse eigenmode with frequency `π k`. -/
@[expose] def scalarStripModePair (k : ℤ) (f : ℝ → ℂ) : ℝ :=
  ∫ t in I₀, (Complex.exp (((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * I) * f t).re

private def reflectedSlice (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then f t else conj (f (-t))

private theorem integrable_reflectedSlice {f : ℝ → ℂ} (hf : Integrable f ν) :
    IntervalIntegrable (reflectedSlice f) volume (-1) 1 := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  rw [show Neg.neg ⁻¹' I₀ = Ioo (-1 : ℝ) 0 by
    ext x
    change (0 < -x ∧ -x < 1) ↔ (-1 < x ∧ x < 0)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]] at hneg
  have hleft : IntegrableOn (fun t : ℝ ↦ f (-t)) (Ioo (-1 : ℝ) 0) :=
    hneg.integrable_comp_of_integrable hf
  have hc : IntegrableOn (fun t : ℝ ↦ conj (f (-t))) (Ioo (-1 : ℝ) 0) :=
    Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hleft
  have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 0)).2 hc
  have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hf
  apply IntervalIntegrable.trans (b := 0)
  · apply hl.congr_uIoo
    rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    intro t ht
    rw [reflectedSlice, ite_eq_right (not_le.mpr ht.2)]
  · apply hr.congr_uIoo
    rw [uIoo_of_le zero_le_one]
    intro t ht
    rw [reflectedSlice, ite_eq_left ht.1.le]

private theorem fourierCoeffOn_reflectedSlice {f : ℝ → ℂ} (hf : Integrable f ν) (k : ℤ) :
    fourierCoeffOn (show (-1 : ℝ) < 1 by norm_num) (reflectedSlice f) (-k) =
      (scalarStripModePair k f : ℂ) := by
  let e (t : ℝ) := Complex.exp (((Real.pi * (k : ℝ) * t : ℝ) : ℂ) * I)
  have heC : Continuous e := by dsimp only [e]; fun_prop
  have heN (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have heNeg (t : ℝ) : e (-t) = conj (e t) := by
    dsimp only [e]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    congr 1
    push_cast
    ring
  have hMul (g : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b) :
      IntervalIntegrable (fun t ↦ e t * g t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
    exact hg.bdd_mul heC.aestronglyMeasurable (ae_of_all _ fun t ↦ (heN t).le)
  have hInt := integrable_reflectedSlice hf
  have hfi := hMul f zero_le_one ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hf)
  let c := ∫ t in (0 : ℝ)..1, e t * f t
  have hplus : (∫ t in (0 : ℝ)..1, e t * reflectedSlice f t) = c := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change e t * reflectedSlice f t = e t * f t
    rw [reflectedSlice, ite_eq_left ht.1.le]
  have hminus : (∫ t in (-1 : ℝ)..0, e t * reflectedSlice f t) = conj c := by
    calc
      _ = ∫ t in (-1 : ℝ)..0, conj (e (-t) * f (-t)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        change e t * reflectedSlice f t = conj (e (-t) * f (-t))
        rw [reflectedSlice, ite_eq_right (not_le.mpr ht.2), heNeg, map_mul, Complex.conj_conj]
      _ = ∫ t in (0 : ℝ)..1, conj (e t * f t) := by
        simpa only [neg_zero, neg_neg] using
          (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
            (fun t ↦ conj (e t * f t)))
      _ = _ := intervalIntegral.intervalIntegral_conj
  have hC : scalarStripModePair k f = c.re := by
    change (∫ t in I₀, (e t * f t).re) = c.re
    have h := intervalIntegral.intervalIntegral_re hfi
    rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at h
    exact h
  have hFourier (t : ℝ) :
      fourier (-(-k)) (t : AddCircle ((1 : ℝ) - (-1))) = e t := by
    rw [fourier_coe_apply, neg_neg]
    dsimp only [e]
    congr 1
    norm_num
    ring
  rw [fourierCoeffOn_eq_integral]
  simp only [hFourier, smul_eq_mul]
  have hInt' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1 hInt
  have hLeft : IntervalIntegrable (reflectedSlice f) volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (hInt'.mono_set fun _ h ↦ ⟨h.1, h.2.trans zero_lt_one⟩)
  have hRight : IntervalIntegrable (reflectedSlice f) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hInt'.mono_set fun _ h ↦ ⟨(by norm_num : (-1 : ℝ) < 0).trans h.1, h.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hMul (reflectedSlice f) (by norm_num) hLeft) (hMul (reflectedSlice f) zero_le_one hRight),
    hminus, hplus, hC]
  apply Complex.ext <;> norm_num [Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

/-- All real transverse modes suffice, since conjugate reflection gives the
full complex Fourier coefficients on the doubled interval. -/
theorem ae_eq_zero_of_scalarStripModePair_eq_zero {f : ℝ → ℂ} (hf : Integrable f ν)
    (h : ∀ k : ℤ, scalarStripModePair k f = 0) : f =ᵐ[ν] 0 := by
  have hf' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
    (integrable_reflectedSlice hf)
  have hzero := hf'.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero (by norm_num) (fun k ↦ by
    simpa only [neg_neg, h (-k), Complex.ofReal_zero] using fourierCoeffOn_reflectedSlice hf (-k))
  have hle : ν ≤ volume.restrict (Ioc (-1 : ℝ) 1) := Measure.restrict_mono_set volume
    (fun _ ht ↦ ⟨by linarith [ht.1], ht.2.le⟩)
  filter_upwards [hzero.filter_mono (ae_mono hle), ae_restrict_mem measurableSet_Ioo] with t ht ht'
  rwa [reflectedSlice, ite_eq_left ht'.1.le] at ht

end JainFirst.Native.StripAnalysis

