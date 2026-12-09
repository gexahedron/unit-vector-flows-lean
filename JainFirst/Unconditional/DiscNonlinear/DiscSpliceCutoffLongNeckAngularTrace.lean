module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Absolute angular trace control on the fixed-width neck. This bound
does not grow with the longitudinal neck length and only uses derivatives
within the genuine closed angular interval. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform L¹ trace estimate along one transverse fibre. It allows the
actual frozen-covector evaluations at a pair of moving planes to be
small *relative to* the original physical jets, without ever replacing
the native boundary condition by an exactly frozen one. -/
theorem longNeck_angular_trace_le
    (u d : ℝ → E) {H : ℝ} (hH : 0 ≤ H)
    (hu : ContinuousOn u (Icc 0 H)) (hd : ContinuousOn d (Icc 0 H))
    (hD : ∀ t ∈ Icc 0 H, HasDerivWithinAt u (d t) (Icc 0 H) t) :
    H * (‖u 0‖ + ‖u H‖) ≤
      2 * (∫ t in 0..H, ‖u t‖) + H * (∫ t in 0..H, ‖d t‖) := by
  have hInt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
      ∫ x in a..b, d x = u b - u a := by
    have hS : Icc a b ⊆ Icc 0 H := Icc_subset_Icc ha hb
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hu.mono hS)
    · intro x hx
      exact (hD x (hS (Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb))
    · exact (hd.mono hS).intervalIntegrable_of_Icc hab
  have hEach (s : ℝ) (hs : s ∈ Icc 0 H) :
      ‖u 0‖ + ‖u H‖ ≤ 2 * ‖u s‖ + ∫ x in 0..H, ‖d x‖ := by
    have h₁ : ‖u 0‖ ≤ ‖u s‖ + ∫ x in 0..s, ‖d x‖ := by
      calc
        ‖u 0‖ = ‖u s + -(u s-u 0)‖ := congrArg norm (by abel)
        _ ≤ ‖u s‖ + ‖-(u s-u 0)‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_neg, ← hInt le_rfl hs.1 hs.2]
          exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm
            (f := d) (μ := volume) hs.1)
    have h₂ : ‖u H‖ ≤ ‖u s‖ + ∫ x in s..H, ‖d x‖ := by
      calc
        ‖u H‖ = ‖u s + (u H-u s)‖ := congrArg norm (by abel)
        _ ≤ ‖u s‖ + ‖u H-u s‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [← hInt hs.1 hs.2 le_rfl]
          exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm
            (f := d) (μ := volume) hs.2)
    have hLeft : IntervalIntegrable (fun x ↦ ‖d x‖) volume 0 s :=
      (hd.norm.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hRight : IntervalIntegrable (fun x ↦ ‖d x‖) volume s H :=
      (hd.norm.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
    have heq := intervalIntegral.integral_add_adjacent_intervals hLeft hRight
    linarith
  let B := ∫ t in 0..H, ‖d t‖
  have hi : IntervalIntegrable (fun s ↦ 2 * ‖u s‖) volume 0 H :=
    (continuousOn_const.mul hu.norm).intervalIntegrable_of_Icc hH
  have constInt (x : ℝ) : IntervalIntegrable (fun _ : ℝ ↦ x) volume 0 H :=
    continuous_const.intervalIntegrable _ _
  have hcomp := intervalIntegral.integral_mono_on hH
    (constInt (‖u 0‖ + ‖u H‖)) (hi.add (constInt B)) hEach
  rw [intervalIntegral.integral_add hi (constInt B),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,intervalIntegral.integral_const] at hcomp
  simpa only [sub_zero,smul_eq_mul,B] using hcomp

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_angular_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_angular_trace_le
