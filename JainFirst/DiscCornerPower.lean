module

public import JainFirst.CornerHolomorphicPower
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! A single holomorphic weight on the original marked unit disc. -/

public noncomputable section

open Complex ComplexConjugate BigOperators Function Metric Set
open scoped ContDiff

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The linear factor vanishing at a marked point on the unit circle. -/
def discCornerFactor (a : Circle) (z : ℂ) : ℂ := 1 - conj (a : ℂ) * z

private theorem conj_circle_mul_self (a : Circle) : conj (a : ℂ) * (a : ℂ) = 1 := by
  rw [Complex.conj_mul']
  simp

theorem discCornerFactor_eq (a : Circle) (z : ℂ) :
    discCornerFactor a z = -conj (a : ℂ) * (z - a) := by
  rw [discCornerFactor, neg_mul, mul_sub, conj_circle_mul_self]
  ring

theorem norm_discCornerFactor (a : Circle) (z : ℂ) :
    ‖discCornerFactor a z‖ = ‖z - a‖ := by
  rw [discCornerFactor_eq, norm_mul, norm_neg, Complex.norm_conj, Circle.norm_coe, one_mul]

private theorem discCornerFactor_re_pos (a : Circle) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hne : z ≠ a) : 0 < (discCornerFactor a z).re := by
  let w := conj (a : ℂ) * z
  have hw : ‖w‖ ≤ 1 := by simpa only [w, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul] using hz
  have hr : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  change 0 < (1 - w).re
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne hr ?_
  intro he
  have hsq : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith only [hw, norm_nonneg w]
  have hi : w.im = 0 := by
    rw [he, one_mul] at hsq
    nlinarith only [hsq, sq_nonneg w.im]
  have hone : w = 1 := Complex.ext (he.trans Complex.one_re.symm) (hi.trans Complex.one_im.symm)
  have hf : discCornerFactor a z = 0 := by
    change 1 - w = 0
    rw [hone, sub_self]
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (by rw [← norm_discCornerFactor, hf, norm_zero])))

/-- A global holomorphic multiplier for filling several marked points simultaneously. -/
def discCornerPower {ι : Type*} [Fintype ι] (a : ι → Circle) (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((β : ℂ) * ∑ i, Complex.log (discCornerFactor (a i) z))

theorem discCornerPower_ne_zero {ι : Type*} [Fintype ι] (a : ι → Circle) (β : ℝ) (z : ℂ) :
    discCornerPower a β z ≠ 0 := Complex.exp_ne_zero _

/-- Its norm is the product of the ordinary powers of the physical distances to the marks. -/
theorem norm_discCornerPower {ι : Type*} [Fintype ι] (a : ι → Circle) (β : ℝ) (z : ℂ) :
    ‖discCornerPower a β z‖ = ∏ i, Real.exp (β * Real.log ‖z - (a i : ℂ)‖) := by
  rw [discCornerPower, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
  simp_rw [Complex.log_re, norm_discCornerFactor]

private theorem hasDerivAt_discCornerLog (a : Circle) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hne : z ≠ a) :
    HasDerivAt (fun w ↦ Complex.log (discCornerFactor a w)) (z - a)⁻¹ z := by
  have hs : discCornerFactor a z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inl (discCornerFactor_re_pos a hz hne))
  have k : -conj (a : ℂ) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro h
    have hn := congrArg norm h
    rw [norm_conj, norm_zero, Circle.norm_coe] at hn
    exact one_ne_zero hn
  have hf : (fun w : ℂ ↦ -conj (a : ℂ) * (w - a)) = discCornerFactor a := by
    funext w
    exact (discCornerFactor_eq a w).symm
  have hF : HasDerivAt (discCornerFactor a) (-conj (a : ℂ)) z := by
    rw [← hf]
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id z).sub_const (a : ℂ)).const_mul (-conj (a : ℂ))
  have h := (Complex.hasDerivAt_log hs).comp z hF
  rw [discCornerFactor_eq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ k, mul_one] at h
  exact h

/-- The logarithmic derivative has one simple pole at each actual marked point. -/
theorem hasDerivAt_discCornerPower {ι : Type*} [Fintype ι] (a : ι → Circle) (β : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hne : ∀ i, z ≠ a i) :
    HasDerivAt (discCornerPower a β)
      (discCornerPower a β z * ((β : ℂ) * ∑ i, (z - (a i : ℂ))⁻¹)) z := by
  have hs := (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ ↦ hasDerivAt_discCornerLog (a i) hz (hne i)).const_mul (β : ℂ)
  exact (Complex.hasDerivAt_exp ((β : ℂ) * ∑ i, Complex.log (discCornerFactor (a i) z))).comp z hs

/-- The multiplier is smooth in an ambient neighborhood of every unmarked closed-disc point. -/
theorem contDiffAt_discCornerPower {ι : Type*} [Fintype ι] (a : ι → Circle) (β : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hne : ∀ i, z ≠ a i) : ContDiffAt ℝ ∞ (discCornerPower a β) z := by
  have h (i : ι) : ContDiffAt ℂ ω (fun w ↦ Complex.log (discCornerFactor (a i) w)) z := by
    apply (Complex.contDiffAt_log (Complex.mem_slitPlane_iff.mpr
      (Or.inl (discCornerFactor_re_pos (a i) hz (hne i))))).comp z
    exact contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  have hh : ContDiffAt ℂ ω (discCornerPower a β) z :=
    (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ h i)).cexp
  exact (hh.analyticAt.restrictScalars (𝕜 := ℝ)).contDiffAt

end JainFirst.CornerCap
