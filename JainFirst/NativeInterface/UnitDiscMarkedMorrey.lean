module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Sobolev.Morrey.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed
import TauCeti.MeasureTheory.Measure.OpenPos

/-! Gradient-only Morrey displacement from the literal mark `1` on the
closed complex unit disc, viewed as a real two-dimensional domain. -/

public noncomputable section

open MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Finite constant independent of the field and of its observation point.
Only open-disc real first derivatives enter. The two endpoint values are
taken by continuity on the genuine closed disc. -/
theorem exists_enorm_sub_one_le_unitDisc_sqrt_eLpNorm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℂ → V},
      ContDiffOn ℝ 1 f (ball 0 1) → ContinuousOn f (closedBall 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ‖f z - f 1‖ₑ ≤ ENNReal.ofReal (C * Real.sqrt ‖z - 1‖) *
          eLpNorm (fderiv ℝ f) (4 : ℝ≥0∞) (volume.restrict (ball 0 1)) := by
  let μ : Measure ℂ := volume
  let volOne : ℝ := μ.real (ball 0 1)
  have hω : 0 < volOne := Metric.measureReal_ball_pos μ 0 one_pos
  let B : ℝ := 32 / volOne
  let K : ℝ := (3 * volOne) ^ (3 / 4 : ℝ)
  let A : ℝ := B * (K * Real.sqrt 4)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hA : 0 ≤ A := mul_nonneg hB (mul_nonneg hK (Real.sqrt_nonneg _))
  refine ⟨2 * A, mul_nonneg (by norm_num) hA, ?_⟩
  intro f hf hfc z hz
  by_cases hz1 : z = 1
  · simp [hz1]
  let r : ℝ := ‖z - 1‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hz₀ : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hr₂ : r ≤ 2 := calc
    r = ‖z - (1 : ℂ)‖ := rfl
    _ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_one]
      linarith
  let c : ℂ := ((1 - r / 2 : ℝ) : ℂ)
  let U : Set ℂ := ball 0 1 ∩ ball 1 (2 * r)
  let S : Set ℂ := ball c (r / 2)
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUc : Convex ℝ U := (convex_ball (0 : ℂ) 1).inter (convex_ball 1 (2 * r))
  have hUsub : U ⊆ ball 0 1 := inter_subset_left
  have hc₀ : dist c 0 = 1 - r / 2 := by
    rw [dist_zero_right]
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - r / 2)]
  have hc₁ : dist c 1 = r / 2 := by
    rw [dist_eq_norm]
    dsimp only [c]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (1 - r / 2 : ℝ) - 1 = -(r / 2) by ring, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ r / 2)]
  have hS : S ⊆ U := by
    intro w hw
    have hwc : dist w c < r / 2 := mem_ball.1 hw
    exact ⟨mem_ball.2 (by linarith [dist_triangle w c 0]),
      mem_ball.2 (by linarith [dist_triangle w c 1])⟩
  have hS₀ : μ S ≠ 0 := (measure_ball_pos μ c (by positivity : 0 < r / 2)).ne'
  have hμS : μ S = ENNReal.ofReal ((r / 2) ^ 2 * volOne) := by
    have hμ₁ : μ (ball 0 1) = ENNReal.ofReal volOne :=
      (ofReal_measureReal (measure_ball_lt_top.ne : μ (ball 0 1) ≠ (⊤ : ℝ≥0∞))).symm
    dsimp only [S]
    rw [Measure.addHaar_ball_of_pos μ c (by positivity : 0 < r / 2),
      Complex.finrank_real_complex, hμ₁, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hratio : ENNReal.ofReal ((4 * r) ^ 2 / 2) / μ S = ENNReal.ofReal B := by
    have hden : 0 < (r / 2) ^ 2 * volOne := by positivity
    rw [hμS, ← ENNReal.ofReal_div_of_pos hden]
    congr 1
    refine (div_eq_iff hden.ne').2 ?_
    dsimp only [B]
    calc
      (4 * r) ^ 2 / 2 = 32 * (r / 2) ^ 2 := by ring
      _ = ((32 : ℝ) / volOne * volOne) * (r / 2) ^ 2 := by rw [div_mul_cancel₀ _ hω.ne']
      _ = (32 / volOne) * ((r / 2) ^ 2 * volOne) := by ring
  have hD (w : ℂ) (hw : w ∈ U) : U ⊆ closedBall w (4 * r) := by
    intro x hx
    have hxa : dist x (1 : ℂ) < 2 * r := mem_ball.1 hx.2
    have hwa : dist w (1 : ℂ) < 2 * r := mem_ball.1 hw.2
    exact mem_closedBall.2 (by linarith [dist_triangle x (1 : ℂ) w, dist_comm (1 : ℂ) w])
  have hp : (finrank ℝ ℂ : ℝ≥0) < (4 : ℝ≥0) := by
    norm_num [Complex.finrank_real_complex]
  have hω' : μ.real (ball 0 1) = volOne := rfl
  have hKb : (2 : ℝ) * volOne * (4 - 1) / (4 - 2) = 3 * volOne := by ring
  have hKp : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
  have hDp : (1 - 2 / 4 : ℝ) = 1 / 2 := by norm_num
  have hroot : (4 * r) ^ (1 / 2 : ℝ) = Real.sqrt 4 * Real.sqrt r := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
  let m : V := ⨍ w in S, f w ∂μ
  let N : ℝ≥0∞ := eLpNorm (fderiv ℝ f) 4 (μ.restrict (ball 0 1))
  have hNU : eLpNorm (fderiv ℝ f) 4 (μ.restrict U) ≤ N :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hUsub)
  let a : ℝ := A * Real.sqrt r
  have ha : 0 ≤ a := mul_nonneg hA (Real.sqrt_nonneg _)
  have hmean (w : ℂ) (hw : w ∈ U) : ‖f w - m‖ₑ ≤ ENNReal.ofReal a * N := by
    have hpot := enorm_sub_setAverage_le_of_starConvex_of_finrank_lt
      (μ := μ) hUo (hf.mono hUsub) (hUc.starConvex hw) (hD w hw) hS hS₀ hp
    have hpot' : ‖f w - m‖ₑ ≤ ENNReal.ofReal ((4 * r) ^ 2 / 2) / μ S *
        ENNReal.ofReal (K * (4 * r) ^ (1 / 2 : ℝ)) *
        eLpNorm (fderiv ℝ f) (4 : ℝ≥0∞) (μ.restrict U) := by
      simpa only [Complex.finrank_real_complex, Nat.cast_ofNat, NNReal.coe_ofNat,
        ENNReal.coe_ofNat, hω', hKb, hKp, hDp, K] using hpot
    have hfactor : B * (K * (Real.sqrt 4 * Real.sqrt r)) = a := by
      dsimp only [a, A]
      ring
    rw [hratio, hroot, ← ENNReal.ofReal_mul hB, hfactor] at hpot'
    exact hpot'.trans (mul_le_mul_right hNU _)
  have hclU (w : ℂ) (hw₀ : w ∈ closedBall (0 : ℂ) 1)
      (hw₁ : w ∈ ball (1 : ℂ) (2 * r)) : w ∈ closure U := by
    apply (isOpen_ball : IsOpen (ball (1 : ℂ) (2 * r))).closure_inter
    exact ⟨by rwa [closure_ball (0 : ℂ) one_ne_zero], hw₁⟩
  have hlimit (w : ℂ) (hw₀ : w ∈ closedBall (0 : ℂ) 1)
      (hw₁ : w ∈ ball (1 : ℂ) (2 * r)) : ‖f w - m‖ₑ ≤ ENNReal.ofReal a * N :=
    ContinuousWithinAt.closure_le (hclU w hw₀ hw₁)
      ((continuous_eNorm.continuousAt.comp_continuousWithinAt
        ((hfc w hw₀).sub continuousWithinAt_const)).mono
          (hUsub.trans ball_subset_closedBall))
      continuousWithinAt_const hmean
  have hz₁ : z ∈ ball (1 : ℂ) (2 * r) := mem_ball.2 (by
    rw [dist_eq_norm]
    change r < 2 * r
    linarith)
  have h1₀ : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall, dist_zero_right, norm_one] using (le_rfl : (1 : ℝ) ≤ 1)
  have h1₁ : (1 : ℂ) ∈ ball (1 : ℂ) (2 * r) := mem_ball_self (by positivity)
  change ‖f z - f 1‖ₑ ≤ ENNReal.ofReal ((2 * A) * Real.sqrt r) * N
  calc
    ‖f z - f 1‖ₑ ≤ ‖f z - m‖ₑ + ‖f 1 - m‖ₑ := by
      simpa only [eDist_eq_eNorm_sub] using edist_triangle_right (f z) (f 1) m
    _ ≤ ENNReal.ofReal a * N + ENNReal.ofReal a * N :=
      add_le_add (hlimit z hz hz₁) (hlimit 1 h1₀ h1₁)
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add ha ha,
        show a + a = (2 * A) * Real.sqrt r by dsimp only [a]; ring]

end JainFirst.NativeInterface

/-- info: 'JainFirst.NativeInterface.exists_enorm_sub_one_le_unitDisc_sqrt_eLpNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_enorm_sub_one_le_unitDisc_sqrt_eLpNorm
