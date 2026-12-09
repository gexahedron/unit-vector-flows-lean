module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.MetricSpace.Bounded

/-! Decaying smooth solutions of a real trajectory equation with constant tails. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

private theorem hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (x s : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in x..y, f t) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    ContDiff ℝ ∞ (fun y ↦ ∫ t in x..y, f t) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s ↦ (hasDerivAt_primitive hf.continuous x s).differentiableAt, ?_⟩
  have h : deriv (fun y ↦ ∫ t in x..y, f t) = f :=
    funext fun s ↦ (hasDerivAt_primitive hf.continuous x s).deriv
  rw [h]
  exact hf

private theorem primitive_eq_add_of_constant {f : ℝ → ℝ} (hf : Continuous f)
    (x y z c : ℝ) (h : EqOn f (fun _ ↦ c) (uIcc y z)) :
    (∫ t in x..z, f t) = (∫ t in x..y, f t) + (z - y) * c := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable x y)
    (hf.intervalIntegrable y z)]
  congr 1
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_eq_mul]

/-- If the ordered constant tail coefficients avoid the interval between the
two admissible rates, each smooth compactly supported forcing has a smooth
solution with its first jet decaying at the chosen rate. -/
theorem exists_scalarTrajectory_solution_of_ordered_tails
    (b g : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) (hgC : HasCompactSupport g)
    {left right rate R₀ : ℝ} (hOrder : left ≤ right)
    (hLeftRate : rate ≤ |left|) (hRightRate : rate ≤ |right|)
    (hLeft : ∀ s ≤ -R₀, b s = left) (hRight : ∀ s ≥ R₀, b s = right) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ s, deriv u s + b s * u s = g s) ∧
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s, R ≤ |s| →
        ‖u s‖ + ‖deriv u s‖ ≤ C * Real.exp (-(rate * |s|)) := by
  obtain ⟨R₁, hR₁⟩ := hgC.isBounded.subset_closedBall (0 : ℝ)
  let R := max 1 (max R₀ (R₁ + 1))
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRR₁ : R₁ < R := (lt_add_one R₁).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))
  have hg0 (s : ℝ) (hs : R ≤ |s|) : g s = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hball := hR₁ h
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    exact (hRR₁.trans_le hs).not_ge hball
  let B (s : ℝ) := ∫ t in (0 : ℝ)..s, b t
  have hBdiff : ContDiff ℝ ∞ B := contDiff_primitive hb 0
  let F (s : ℝ) := Real.exp (B s) * g s
  have hFdiff : ContDiff ℝ ∞ F := hBdiff.exp.mul hg
  let start := if 0 ≤ left then -R else R
  let H (s : ℝ) := ∫ t in start..s, F t
  let u (s : ℝ) := Real.exp (-B s) * H s
  have hHd : ContDiff ℝ ∞ H := contDiff_primitive hFdiff start
  have hu : ContDiff ℝ ∞ u := hBdiff.neg.exp.mul hHd
  have hUD (s : ℝ) : deriv u s + b s * u s = g s := by
    have hD := ((hasDerivAt_primitive hb.continuous 0 s).neg.exp.mul
      (hasDerivAt_primitive hFdiff.continuous start s)).deriv
    change deriv u s = Real.exp (-B s) * -b s * H s + Real.exp (-B s) * F s at hD
    rw [hD]
    change Real.exp (-B s) * -b s * H s + Real.exp (-B s) * (Real.exp (B s) * g s) +
      b s * (Real.exp (-B s) * H s) = _
    rw [← mul_assoc (Real.exp (-B s)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    ring
  have hgL (s : ℝ) (hs : s ≤ -R) : g s = 0 :=
    hg0 s (by rw [abs_of_nonpos (hs.trans (neg_nonpos.mpr hR))]; linarith)
  have hgR (s : ℝ) (hs : R ≤ s) : g s = 0 :=
    hg0 s (by rwa [abs_of_nonneg (hR.trans hs)])
  have hBL (s : ℝ) (hs : s ≤ -R) : B s = B (-R) + (s + R) * left := by
    have h := primitive_eq_add_of_constant hb.continuous 0 (-R) s left (by
      rw [uIcc_of_ge hs]
      exact fun t ht ↦ hLeft t (ht.2.trans (neg_le_neg hRR₀)))
    simpa only [B, sub_neg_eq_add] using h
  have hBR (s : ℝ) (hs : R ≤ s) : B s = B R + (s - R) * right :=
    primitive_eq_add_of_constant hb.continuous 0 R s right (by
      rw [uIcc_of_le hs]
      exact fun t ht ↦ hRight t (hRR₀.trans ht.1))
  have hHL (s : ℝ) (hs : s ≤ -R) : H s = H (-R) := by
    have h := primitive_eq_add_of_constant hFdiff.continuous start (-R) s 0 (by
      rw [uIcc_of_ge hs]
      intro t ht
      simp [F, hgL t ht.2])
    simpa only [H, mul_zero, add_zero] using h
  have hHR (s : ℝ) (hs : R ≤ s) : H s = H R := by
    have h := primitive_eq_add_of_constant hFdiff.continuous start R s 0 (by
      rw [uIcc_of_le hs]
      intro t ht
      simp [F, hgR t ht.1])
    simpa only [H, mul_zero, add_zero] using h
  let CL := Real.exp (-B (-R) - R * left) * ‖H (-R)‖
  let CR := Real.exp (-B R + R * right) * ‖H R‖
  have hCL : 0 ≤ CL := by dsimp only [CL]; positivity
  have hCR : 0 ≤ CR := by dsimp only [CR]; positivity
  have hUL (s : ℝ) (hs : s ≤ -R) : ‖u s‖ ≤ CL * Real.exp (-(rate * |s|)) := by
    rw [show u s = Real.exp (-B s) * H s from rfl, hHL s hs]
    by_cases hl : 0 ≤ left
    · have hzero : H (-R) = 0 := by simp [H, start, hl]
      rw [hzero, mul_zero, norm_zero]
      exact mul_nonneg hCL (Real.exp_pos _).le
    · have hl₀ : left ≤ -rate := by
        rw [abs_of_neg (lt_of_not_ge hl)] at hLeftRate
        linarith
      have hs₀ : s ≤ 0 := hs.trans (neg_nonpos.mpr hR)
      have hE : Real.exp (-s * left) ≤ Real.exp (-(rate * |s|)) := by
        rw [abs_of_nonpos hs₀]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hl₀ (neg_nonneg.mpr hs₀)
        linarith
      have he : -(B (-R) + (s + R) * left) = (-B (-R) - R * left) + (-s * left) := by ring
      rw [hBL s hs, he, Real.exp_add, norm_mul, Real.norm_of_nonneg (by positivity)]
      calc
        _ = CL * Real.exp (-s * left) := by dsimp only [CL]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE hCL
  have hUR (s : ℝ) (hs : R ≤ s) : ‖u s‖ ≤ CR * Real.exp (-(rate * |s|)) := by
    rw [show u s = Real.exp (-B s) * H s from rfl, hHR s hs]
    by_cases hl : 0 ≤ left
    · have hright : rate ≤ right := by
        rw [abs_of_nonneg (hl.trans hOrder)] at hRightRate
        exact hRightRate
      have hs₀ : 0 ≤ s := hR.trans hs
      have hE : Real.exp (-s * right) ≤ Real.exp (-(rate * |s|)) := by
        rw [abs_of_nonneg hs₀]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left hright hs₀]
      have he : -(B R + (s - R) * right) = (-B R + R * right) + (-s * right) := by ring
      rw [hBR s hs, he, Real.exp_add, norm_mul, Real.norm_of_nonneg (by positivity)]
      calc
        _ = CR * Real.exp (-s * right) := by dsimp only [CR]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE hCR
    · have hzero : H R = 0 := by simp [H, start, hl]
      rw [hzero, mul_zero, norm_zero]
      exact mul_nonneg hCR (Real.exp_pos _).le
  let C := (1 + ‖left‖ + ‖right‖) * (CL + CR)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨u, hu, hUD, C, R, hC, hR, fun s hs ↦ ?_⟩
  have hRsign : s ≤ -R ∨ R ≤ s := by
    by_cases h : 0 ≤ s
    · exact Or.inr (by rwa [abs_of_nonneg h] at hs)
    · left
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      linarith
  have hB : ‖b s‖ ≤ ‖left‖ + ‖right‖ := hRsign.elim
    (fun h ↦ by
      rw [hLeft s (h.trans (neg_le_neg hRR₀))]
      exact le_add_of_nonneg_right (norm_nonneg _))
    (fun h ↦ by
      rw [hRight s (hRR₀.trans h)]
      exact le_add_of_nonneg_left (norm_nonneg _))
  have hU : ‖u s‖ ≤ (CL + CR) * Real.exp (-(rate * |s|)) := hRsign.elim
    (fun h ↦ (hUL s h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hCR) (Real.exp_pos _).le))
    (fun h ↦ (hUR s h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hCL) (Real.exp_pos _).le))
  have hD : deriv u s = -(b s * u s) := by linarith only [hUD s, hg0 s hs]
  rw [hD, norm_neg, norm_mul (b s) (u s)]
  calc
    _ ≤ ‖u s‖ + (‖left‖ + ‖right‖) * ‖u s‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    _ = (1 + ‖left‖ + ‖right‖) * ‖u s‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hU (by positivity)).trans_eq (by dsimp only [C]; ring)

end JainFirst.Native.StripAnalysis

