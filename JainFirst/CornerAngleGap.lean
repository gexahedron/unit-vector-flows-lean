module

public import JainFirst.CornerHolomorphicPower
public import JainFirst.Native.StripAnalysis.StripScalarAngleFredholm
import all JainFirst.CornerHolomorphicPower
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import Mathlib.Algebra.Order.Floor.Ring

/-! The actual mode gap persists along the end rotation used to fill a corner. -/

public noncomputable section

open Complex Set

namespace JainFirst.CornerCap

open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private theorem scalarModeGap_of_angle_mem {δ q : ℝ} (hq : q ∈ Ioo δ (Real.pi - δ)) (j : ℤ) :
    δ < |scalarStripModeRate j + q| := by
  change δ < |Real.pi * (j : ℝ) + q|
  by_cases hj : 0 ≤ j
  · have hj' : 0 ≤ (j : ℝ) := by exact_mod_cast hj
    have hl : δ < Real.pi * (j : ℝ) + q := by
      linarith [hq.1, mul_nonneg Real.pi_pos.le hj']
    exact hl.trans_le (le_abs_self _)
  · have hj₁ : j ≤ -1 := by omega
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj₁
    have h := mul_le_mul_of_nonneg_left hj' Real.pi_pos.le
    have hr : δ < -(Real.pi * (j : ℝ) + q) := by linarith [hq.2]
    exact hr.trans_le (neg_le_abs _)

/-- The half-disc multiplier's angle lies in the same admissible interval as each
normalized transverse end mode. -/
theorem fourCornerAngle_mem_gap {δ : ℝ} (hδ : δ < Real.pi / 4) :
    -(Real.pi * fourCornerExponent δ) ∈ Ioo δ (Real.pi - δ) := by
  have h : -(Real.pi * fourCornerExponent δ) = Real.pi / 2 - δ := by
    unfold fourCornerExponent
    field_simp
    ring
  rw [h]
  exact ⟨by linarith, by linarith [Real.pi_pos]⟩

/-- For a transverse scalar end, reduce its angle modulo `π`, retaining the
orientation sign, and interpolate in the component with no selected weighted modes. -/
theorem exists_normalized_cornerAngle_homotopy {δ q : ℝ} (hδ : δ < Real.pi / 4)
    (hGap : ∀ j : ℤ, δ < |scalarStripModeRate j + q|) :
    ∃ (m : ℤ) (q₀ : ℝ), q = q₀ + (m : ℝ) * Real.pi ∧
      q₀ ∈ Ioo δ (Real.pi - δ) ∧ Real.sin q = (-1 : ℝ) ^ m * Real.sin q₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, δ < |scalarStripModeRate j +
        ((1 - t) * q₀ + t * (-(Real.pi * fourCornerExponent δ)))| := by
  let m := ⌊q / Real.pi⌋
  let q₀ := q - (m : ℝ) * Real.pi
  have hq₀ : 0 ≤ q₀ := sub_nonneg.mpr ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le _))
  have hqπ : q₀ < Real.pi := by
    have h := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (q / Real.pi))
    change q - (m : ℝ) * Real.pi < Real.pi
    change q < ((m : ℝ) + 1) * Real.pi at h
    linarith
  have he : q = q₀ + (m : ℝ) * Real.pi := by simp [q₀]
  have hG (j : ℤ) : δ < |scalarStripModeRate j + q₀| := by
    convert hGap (j - m) using 2
    simp only [scalarStripModeRate, Int.cast_sub, q₀]
    ring
  have hq : q₀ ∈ Ioo δ (Real.pi - δ) := by
    constructor
    · have h := hG 0
      simpa only [scalarStripModeRate, Int.cast_zero, mul_zero, zero_add, abs_of_nonneg hq₀] using h
    · have h := hG (-1)
      simp only [scalarStripModeRate, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at h
      rw [abs_of_nonpos (by linarith)] at h
      linarith
  refine ⟨m, q₀, he, hq, ?_, ?_⟩
  · rw [he, Real.sin_add_int_mul_pi]
  · intro t ht j
    apply scalarModeGap_of_angle_mem _ j
    exact (convex_Ioo δ (Real.pi - δ)) hq (fourCornerAngle_mem_gap hδ)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end JainFirst.CornerCap
