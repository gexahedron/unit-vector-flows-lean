module

public import JainFirst.CornerCapWeightedHalfDisc
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import all JainFirst.CornerCapWeightedHalfDisc

/-! A holomorphic power straightens the radial traces with the exact four-jet weight. -/

public noncomputable section

open Complex Set
open scoped ContDiff

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Put the branch cut below the closed upper half-plane. -/
def upperCornerLog (z : ℂ) : ℂ := Complex.log (-Complex.I * z) + (Real.pi / 2 : ℝ) * Complex.I

/-- The holomorphic corner multiplier in these coordinates. -/
def upperCornerPower (a : ℝ) (z : ℂ) : ℂ := Complex.exp ((a : ℂ) * upperCornerLog z)

/-- The exponent that cancels both the growing end weight and the cylindrical area
factor for the ordinary Cauchy--Riemann target in exponent four. -/
def fourCornerExponent (δ : ℝ) : ℝ := δ / Real.pi - 1 / 2

private theorem neg_I_mul_mem_slitPlane {z : ℂ} (hIm : 0 ≤ z.im) (hz : z ≠ 0) :
    -Complex.I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
    Complex.I_im, neg_one_mul, zero_sub, neg_neg, Complex.mul_im, zero_add]
  by_cases h : z.im = 0
  · right
    have hRe : z.re ≠ 0 := fun hRe ↦ hz (Complex.ext (hRe.trans Complex.zero_re.symm)
      (h.trans Complex.zero_im.symm))
    exact neg_ne_zero.mpr hRe
  · exact Or.inl (lt_of_le_of_ne hIm (Ne.symm h))

private theorem upperCornerLog_re (z : ℂ) : (upperCornerLog z).re = Real.log ‖z‖ := by
  simp only [upperCornerLog, Complex.add_re, Complex.log_re, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]

theorem upperCornerPower_ne_zero (a : ℝ) (z : ℂ) : upperCornerPower a z ≠ 0 := Complex.exp_ne_zero _

theorem norm_upperCornerPower (a : ℝ) (z : ℂ) :
    ‖upperCornerPower a z‖ = radialWeight a z := by
  simp only [upperCornerPower, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, upperCornerLog_re, radialWeight]

private theorem hasDerivAt_upperCornerLog {z : ℂ} (hIm : 0 ≤ z.im) (hz : z ≠ 0) :
    HasDerivAt upperCornerLog z⁻¹ z := by
  have h := ((Complex.hasDerivAt_log (neg_I_mul_mem_slitPlane hIm hz)).comp z
    ((hasDerivAt_id z).const_mul (-Complex.I))).add_const ((Real.pi / 2 : ℝ) * Complex.I)
  have he : (-Complex.I * z)⁻¹ * (-Complex.I * 1) = z⁻¹ := by
    rw [mul_one, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero), mul_one]
  unfold upperCornerLog
  simpa only [Function.comp_def, he] using h

theorem hasDerivAt_upperCornerPower (a : ℝ) {z : ℂ} (hIm : 0 ≤ z.im) (hz : z ≠ 0) :
    HasDerivAt (upperCornerPower a) ((a : ℂ) * upperCornerPower a z * z⁻¹) z := by
  have h := (Complex.hasDerivAt_exp ((a : ℂ) * upperCornerLog z)).comp z
    ((hasDerivAt_upperCornerLog hIm hz).const_mul (a : ℂ))
  have he : Complex.exp ((a : ℂ) * upperCornerLog z) * ((a : ℂ) * z⁻¹) =
      (a : ℂ) * Complex.exp ((a : ℂ) * upperCornerLog z) * z⁻¹ := by ring
  unfold upperCornerPower
  simpa only [Function.comp_def, he] using h

theorem contDiffAt_upperCornerPower (a : ℝ) {z : ℂ} (hIm : 0 ≤ z.im) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (upperCornerPower a) z := by
  have hlog : ContDiffAt ℂ ω (fun w ↦ Complex.log (-Complex.I * w)) z :=
    (Complex.contDiffAt_log (neg_I_mul_mem_slitPlane hIm hz)).comp z
      (contDiffAt_const.mul contDiffAt_id)
  have h : ContDiffAt ℂ ω (upperCornerPower a) z :=
    (contDiffAt_const.mul (hlog.add contDiffAt_const)).cexp
  exact (h.analyticAt.restrictScalars (𝕜 := ℝ)).contDiffAt

/-- The positive radial edge sees a positive real multiplier. -/
theorem upperCornerPower_ofReal (a : ℝ) {r : ℝ} (hr : 0 < r) :
    upperCornerPower a (r : ℂ) = (Real.exp (a * Real.log r) : ℂ) := by
  rw [upperCornerPower, upperCornerLog, Complex.log_mul_ofReal _ hr _ (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_neg_I]
  have h : (↑(Real.log r) : ℂ) + -(↑Real.pi / 2) * Complex.I + ↑(Real.pi / 2) * Complex.I =
      (↑(Real.log r) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- The negative radial edge sees the prescribed constant rotation. -/
theorem upperCornerPower_neg_ofReal (a : ℝ) {r : ℝ} (hr : 0 < r) :
    upperCornerPower a (-(r : ℂ)) =
      (Real.exp (a * Real.log r) : ℂ) * Complex.exp ((Real.pi * a : ℝ) * Complex.I) := by
  rw [upperCornerPower, upperCornerLog, show -Complex.I * (-(r : ℂ)) = Complex.I * r by ring,
    Complex.log_mul_ofReal _ hr _ Complex.I_ne_zero, Complex.log_I]
  have h :
      (a : ℂ) * ((↑(Real.log r) : ℂ) + (↑Real.pi / 2) * Complex.I + ↑(Real.pi / 2) * Complex.I) =
        (↑(a * Real.log r) : ℂ) + (Real.pi * a : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, ← Complex.ofReal_exp]

/-- The absolute value of the weighted multiplier is exactly the reciprocal radius. -/
theorem norm_fourCornerPower_weighted (δ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖(radialWeight (capWeightExponent δ 4) z : ℂ) * upperCornerPower (fourCornerExponent δ) z‖ =
      ‖z‖⁻¹ := by
  rw [norm_mul, norm_upperCornerPower, Complex.norm_real, Real.norm_eq_abs]
  simp only [radialWeight, capWeightExponent, fourCornerExponent, NNReal.coe_ofNat]
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  have h :
      (-δ / Real.pi - 2 / (4 : ℝ)) * Real.log ‖z‖ +
        (δ / Real.pi - 1 / 2) * Real.log ‖z‖ = -Real.log ‖z‖ := by ring
  rw [h, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]

end JainFirst.CornerCap

