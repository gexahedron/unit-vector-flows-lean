module

public import JainFirst.Native.NativeDiscFacePreglueDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative exterior control of the explicit disc insertion

In the closed upper half-plane, adding a nonnegative imaginary height cannot
decrease the norm. This gives the exact displacement formula and the bound
`‖cutoffCayley β ε z - 1‖ ≤ 2 * ε / ‖z‖` away from the node whenever the
cutoff is at most one. The estimate uses the original explicit map, without
a replacement cutoff or a lower bound relating the distance and the scale.
-/

@[expose] public noncomputable section

open Complex Set

namespace JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Nonnegative height increases the distance from zero on the closed upper
half-plane. -/
theorem cutoffCayley_denominator_norm_ge (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖z‖ ≤ ‖z + Complex.I * (ε * β z : ℝ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
    sub_zero, zero_add, add_zero]
  have ht : 0 ≤ ε * β z := mul_nonneg hε (hβ z)
  have hz' : 0 ≤ z.im := hz
  nlinarith [mul_nonneg hz' ht, sq_nonneg (ε * β z)]

/-- Exact displacement from the marked boundary value. -/
theorem cutoffCayley_sub_one (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) (hβ₀ : 0 < β 0) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    cutoffCayley β ε z - 1 =
      (-2 * Complex.I * (ε * β z : ℝ)) / (z + Complex.I * (ε * β z : ℝ)) := by
  have hd := cutoffCayley_denominator_ne_zero β hβ hβ₀ hε hz
  apply (eq_div_iff hd).2
  rw [sub_mul, one_mul, cutoffCayley, div_mul_cancel₀ _ hd]
  ring

/-- The norm of the displacement is exactly twice the imaginary insertion
height divided by the denominator norm. -/
theorem cutoffCayley_norm_sub_one (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) (hβ₀ : 0 < β 0) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖cutoffCayley β ε z - 1‖ =
      2 * (ε * β z) / ‖z + Complex.I * (ε * β z : ℝ)‖ := by
  rw [cutoffCayley_sub_one β hβ hβ₀ hε hz]
  simp [Real.norm_eq_abs, abs_of_pos hε, abs_of_nonneg (hβ z)]

/-- A uniform exterior bound for every nonzero point of the closed upper
half-plane. No comparison between the scale and the point is needed. -/
theorem cutoffCayley_norm_sub_one_le (β : ℂ → ℝ)
    (hβ : ∀ z, 0 ≤ β z) (hβ₀ : 0 < β 0) {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ upperHalfPlane) (hzne : z ≠ 0) (hβ₁ : β z ≤ 1) :
    ‖cutoffCayley β ε z - 1‖ ≤ 2 * ε / ‖z‖ := by
  rw [cutoffCayley_norm_sub_one β hβ hβ₀ hε hz]
  have ht : 0 ≤ ε * β z := mul_nonneg hε.le (hβ z)
  calc
    2 * (ε * β z) / ‖z + Complex.I * (ε * β z : ℝ)‖
        ≤ 2 * (ε * β z) / ‖z‖ :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) ht)
        (norm_pos_iff.mpr hzne) (cutoffCayley_denominator_norm_ge β hβ hε.le hz)
    _ ≤ 2 * ε / ‖z‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg z)
      have h := mul_le_mul_of_nonneg_left hβ₁ hε.le
      nlinarith

end JainFirst.NativeDiscFacePreglue
