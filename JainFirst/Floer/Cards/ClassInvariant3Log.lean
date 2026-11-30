module

public import JainFirst.Floer.Cards.ClassInvariantCompressed
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Closed strip coordinates on the punctured upper half-plane

Rotating the argument before taking its logarithm puts both boundary rays inside the
logarithm's slit plane. This gives one branch continuous on the entire punctured closed
upper half-plane. The affine involution `stripRectification` changes a negative output
end into a positive end without changing its complex orientation.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

/-- The inverse exponential coordinate, using a logarithm cut below the upper half-plane. -/
def stripLog (z : ℂ) : ℂ :=
  -Complex.log (-Complex.I * z) / (Real.pi : ℂ) + Complex.I / 2

private theorem rotated_mem_slitPlane {z : ℂ} (hz : 0 ≤ z.im) (hne : z ≠ 0) :
    -Complex.I * z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : z.im = 0
  · right
    have hre : z.re ≠ 0 := by
      intro h
      exact hne (Complex.ext h hi)
    simpa using hre
  · left
    simpa using lt_of_le_of_ne hz (Ne.symm hi)

/-- The inverse compression is continuous at every nonzero point of the closed upper
half-plane, including both boundary rays. -/
theorem continuousAt_stripLog {z : ℂ} (hz : 0 ≤ z.im) (hne : z ≠ 0) :
    ContinuousAt stripLog z := by
  exact (((continuousAt_const.mul continuousAt_id).clog
    (rotated_mem_slitPlane hz hne)).neg.div_const _).add continuousAt_const

/-- The inverse compression is holomorphic near every nonzero point of the closed upper
half-plane. -/
theorem differentiableAt_stripLog {z : ℂ} (hz : 0 ≤ z.im) (hne : z ≠ 0) :
    DifferentiableAt ℂ stripLog z := by
  exact ((((differentiableAt_const _).mul differentiableAt_id).clog
    (rotated_mem_slitPlane hz hne)).neg.div_const _).add (differentiableAt_const _)

/-- The length coordinate of the inverse compression. -/
theorem stripLog_re (z : ℂ) : (stripLog z).re = -Real.log ‖z‖ / Real.pi := by
  simp [stripLog, Complex.div_ofReal_re, Complex.log_re]

/-- The time coordinate of the inverse compression belongs to the closed unit interval. -/
theorem stripLog_im_mem {z : ℂ} (hz : 0 ≤ z.im) :
    (stripLog z).im ∈ Icc (0 : ℝ) 1 := by
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
    (show 0 ≤ (-Complex.I * z).re by simpa using hz))
  have hlo : -(1 / 2 : ℝ) ≤ -(-Complex.I * z).arg / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [ha.2])
  have hhi : -(-Complex.I * z).arg / Real.pi ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [ha.1])
  have him : (stripLog z).im = -(-Complex.I * z).arg / Real.pi + 1 / 2 := by
    simp [stripLog, Complex.div_ofReal_im, Complex.log_im]
  rw [him]
  constructor <;> linarith

/-- Interior upper half-plane points have strictly interior time coordinate. -/
theorem stripLog_im_mem_Ioo {z : ℂ} (hz : 0 < z.im) :
    (stripLog z).im ∈ Ioo (0 : ℝ) 1 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (-Complex.I * z).re by simpa using hz)))
  have hlo : -(1 / 2 : ℝ) < -(-Complex.I * z).arg / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [ha.2])
  have hhi : -(-Complex.I * z).arg / Real.pi < (1 / 2 : ℝ) :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith [ha.1])
  have him : (stripLog z).im = -(-Complex.I * z).arg / Real.pi + 1 / 2 := by
    simp [stripLog, Complex.div_ofReal_im, Complex.log_im]
  rw [him]
  constructor <;> linarith

/-- Exponentiating the inverse coordinate recovers its nonzero argument. -/
theorem stripExp_stripLog {z : ℂ} (hne : z ≠ 0) :
    stripExp (stripLog z).re (stripLog z).im = z := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : -(Real.pi : ℂ) * stripLog z =
      Complex.log (-Complex.I * z) - (Real.pi : ℂ) / 2 * Complex.I := by
    dsimp [stripLog]
    field_simp
    ring
  have hrec : stripPoint (stripLog z).re (stripLog z).im = stripLog z := by
    simp [stripPoint]
  rw [stripExp, hrec, he, Complex.exp_sub,
    Complex.exp_log (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hne),
    Complex.exp_pi_div_two_mul_I]
  simp [div_eq_mul_inv, Complex.inv_I, mul_right_comm Complex.I z Complex.I]

private theorem rotated_stripExp (s t : ℝ) :
    -Complex.I * stripExp s t =
      Complex.exp (-(Real.pi : ℂ) * stripPoint s t +
        (Real.pi : ℂ) / 2 * Complex.I) := by
  rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I, stripExp]
  ring

/-- The logarithmic coordinate recovers every point of the closed strip. -/
theorem stripLog_stripExp {s t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stripLog (stripExp s t) = stripPoint s t := by
  have him : (-(Real.pi : ℂ) * stripPoint s t +
      (Real.pi : ℂ) / 2 * Complex.I).im = -Real.pi * t + Real.pi / 2 := by
    simp [stripPoint]
  have hlog := Complex.log_exp
    (by rw [him]; nlinarith [Real.pi_pos, ht.2])
    (by rw [him]; nlinarith [Real.pi_pos, ht.1])
  rw [stripLog, rotated_stripExp, hlog]
  field_simp
  ring

/-- Compression is injective on the entire closed strip. -/
theorem stripExp_injOn :
    InjOn (fun z : ℝ × ℝ ↦ stripExp z.1 z.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz w hw h
  have hh := congrArg stripLog h
  rw [stripLog_stripExp hz.2, stripLog_stripExp hw.2] at hh
  exact Prod.ext (by simpa [stripPoint] using congrArg Complex.re hh)
    (by simpa [stripPoint] using congrArg Complex.im hh)

/-- At the puncture, the logarithmic length escapes towards the positive end. -/
theorem tendsto_stripLog_re : Tendsto (fun z : ℂ ↦ (stripLog z).re) (𝓝[≠] 0) atTop := by
  have hn : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_norm_nhdsNE_zero
  simpa only [stripLog_re, Function.comp_def] using
    (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hn)).atTop_div_const Real.pi_pos

/-- Holomorphic rectification of the output strip; the input strip is unchanged. -/
def stripRectification (out : Bool) (z : ℂ) : ℂ := if out then -z + Complex.I else z

/-- Rectification is an involution. -/
theorem stripRectification_involutive (out : Bool) :
    Involutive (stripRectification out) := by
  cases out <;> intro z <;> simp [stripRectification]

/-- Rectification is holomorphic on the whole plane. -/
theorem differentiable_stripRectification (out : Bool) :
    Differentiable ℂ (stripRectification out) := by
  cases out
  · exact differentiable_id
  · exact differentiable_id.neg.add_const _

/-- Rectification reverses length and time together at the output end. -/
theorem stripRectification_stripPoint (out : Bool) (s t : ℝ) :
    stripRectification out (stripPoint s t) =
      stripPoint (if out then -s else s) (if out then 1 - t else t) := by
  cases out <;> apply Complex.ext <;> simp [stripRectification, stripPoint]
  ring

end JainFirst.Floer
