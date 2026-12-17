module

public import JainFirst.Native.StripAnalysis.StripScalarModeIBP
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.StripAnalysis.StripModeSlice
import all JainFirst.Native.StripAnalysis.StripRealFourierUniqueness

/-! Orthogonality of the actual separated real trace modes. -/

public noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

local notation "ν" => (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ)

private theorem integral_real_mode (m : ℤ) :
    (∫ t, Real.cos (scalarStripModeRate m * t) ∂ν) = if m = 0 then 1 else 0 := by
  by_cases h : m = 0
  · subst m
    simp [scalarStripModeRate]
  rw [ite_eq_right h]
  let x := scalarStripModeRate m
  have hx : x ≠ 0 := by
    change Real.pi * (m : ℝ) ≠ 0
    exact mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr h)
  have hD (t : ℝ) : HasDerivAt (fun s ↦ Real.sin (x * s) / x) (Real.cos (x * t)) t := by
    have h' := (((hasDerivAt_id t).const_mul x).sin.div_const x)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hx] using h'
  have hi : IntervalIntegrable (fun t ↦ Real.cos (x * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  change (∫ t, Real.cos (x * t) ∂ν) = 0
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t) hi]
  have hsin : Real.sin x = 0 := by
    simpa only [x, scalarStripModeRate, mul_comm Real.pi] using Real.sin_int_mul_pi m
  simp [hsin]

/-- The actual real coefficient of a separated mode is its longitudinal
profile in the matching mode and zero for all other integer modes. -/
theorem scalarStripModeSlice_modeField (k j : ℤ) (u : ℝ → ℝ) (s : ℝ) :
    scalarStripModeSlice k (scalarStripModeField j u) s = if k = j then u s else 0 := by
  change (∫ t, scalarStripModeProbe k (scalarStripModeField j u) (s, t) ∂ν) = _
  have he (t : ℝ) : scalarStripModeProbe k (scalarStripModeField j u) (s, t) =
      u s * Real.cos (scalarStripModeRate (k - j) * t) := by
    rw [scalarStripModeProbe, scalarStripModeField, scalarStripMode]
    let a := Real.pi * (k : ℝ) * t
    let b := -(scalarStripModeRate j * t)
    change (Complex.exp ((a : ℂ) * I) * ((u s : ℂ) * Complex.exp ((b : ℂ) * I))).re = _
    have hExpo : (a : ℂ) * I + (b : ℂ) * I = ((scalarStripModeRate (k - j) * t : ℝ) : ℂ) * I := by
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2
      simp only [a, b, scalarStripModeRate, Int.cast_sub]
      ring
    rw [show Complex.exp ((a : ℂ) * I) * ((u s : ℂ) * Complex.exp ((b : ℂ) * I)) =
        (u s : ℂ) * (Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I)) by ring,
      ← Complex.exp_add, hExpo, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  simp_rw [he]
  rw [integral_const_mul, integral_real_mode]
  simp only [sub_eq_zero]
  split <;> simp

end JainFirst.Native.StripAnalysis

