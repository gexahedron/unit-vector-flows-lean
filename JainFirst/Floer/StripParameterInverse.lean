module

public import JainFirst.Floer.StripDomain
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import all JainFirst.Floer.StripDomain

/-!
# Smooth coordinates for compactified strip contractions

The native horizontal compactification admits an explicit smooth inverse
on the open interval. Fixed-parameter affine contractions in the compact
square can therefore be read as smooth maps on the closed strip.
-/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The norm denominator is positive on the open horizontal parameter interval. -/
private theorem unstripDenominator_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - (2 * r - 1) ^ 2 := by
  have hlow : 0 < 1 + (2 * r - 1) := by linarith [hr.1]
  have hhigh : 0 < 1 - (2 * r - 1) := by linarith [hr.2]
  nlinarith only [mul_pos hlow hhigh]

/-- The inverse finite longitudinal coordinate of a compactified point. -/
def finiteStripParameter (r : ℝ) : ℝ :=
  (2 * r - 1) / Real.sqrt (1 - (2 * r - 1) ^ 2)

theorem contDiffOn_finiteStripParameter {n : ℕ∞ω} :
    ContDiffOn ℝ n finiteStripParameter (Ioo (0 : ℝ) 1) := by
  have h : ContDiff ℝ n (fun r : ℝ ↦ 1 - (2 * r - 1) ^ 2) := by fun_prop
  exact (show ContDiff ℝ n (fun r : ℝ ↦ 2 * r - 1) by fun_prop).contDiffOn.div
    (h.contDiffOn.sqrt (fun _ hr ↦ (unstripDenominator_pos hr).ne'))
    (fun _ hr ↦ (Real.sqrt_pos.2 (unstripDenominator_pos hr)).ne')

/-- The finite coordinate of an interior compactified point is exact. -/
theorem stripParameter_finiteStripParameter (r : ChordInterval) (hr : (r : ℝ) ∈ Ioo 0 1) :
    stripParameter (finiteStripParameter r) = r := by
  let a : ℝ := 2 * (r : ℝ) - 1
  let b : ℝ := Real.sqrt (1 - a ^ 2)
  let c : ℝ := Real.sqrt (1 + (a / b) ^ 2)
  have hb : 0 < b := Real.sqrt_pos.2 (unstripDenominator_pos hr)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (unstripDenominator_pos hr).le
  have hc2 : c ^ 2 = 1 + (a / b) ^ 2 := Real.sq_sqrt (by positivity)
  have hbc2 : (b * c) ^ 2 = 1 := by
    rw [mul_pow, hc2, mul_add, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hb.ne'), hb2]
    ring
  have hbc : b * c = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hbc2.trans (show (1 : ℝ) = 1 ^ 2 by norm_num)) with h | h
    · exact h
    · linarith [mul_pos hb hc]
  apply Subtype.ext
  change (1 + (a / b) / c) / 2 = (r : ℝ)
  rw [div_div, hbc, div_one]
  dsimp only [a]
  ring

theorem stripParameter_val_mem_Ioo (s : ℝ) : (stripParameter s : ℝ) ∈ Ioo 0 1 := by
  have ha : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hb : (Real.sqrt (1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |s| < Real.sqrt (1 + s ^ 2) := by
    by_contra! h
    have hs := sq_le_sq' (show -|s| ≤ Real.sqrt (1 + s ^ 2) from
      (neg_nonpos.mpr (abs_nonneg s)).trans ha.le) h
    rw [sq_abs, hb] at hs
    linarith
  have h₀ := (lt_div_iff₀ ha).2 (show -1 * Real.sqrt (1 + s ^ 2) < s by
    linarith [(abs_lt.mp habs).1])
  have h₁ := (div_lt_iff₀ ha).2 (show s < 1 * Real.sqrt (1 + s ^ 2) by
    linarith [(abs_lt.mp habs).2])
  change (1 + s / Real.sqrt (1 + s ^ 2)) / 2 ∈ Ioo 0 1
  exact ⟨by linarith, by linarith⟩

theorem contDiff_stripParameter_val {n : ℕ∞ω} : ContDiff ℝ n (fun s ↦ (stripParameter s : ℝ)) := by
  have h : ContDiff ℝ n (fun s : ℝ ↦ 1 + s ^ 2) := by fun_prop
  have h' := h.sqrt (fun s ↦ show (1 : ℝ) + s ^ 2 ≠ 0 by positivity)
  change ContDiff ℝ n (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2)
  exact (contDiff_const.add (contDiff_id.div h' (fun s ↦
    (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + s ^ 2 by positivity)).ne'))).div_const 2

/-- Affine interpolation in the native compact interval. -/
def chordIntervalLerp (a l b : ChordInterval) : ChordInterval :=
  ⟨(1 - (l : ℝ)) * (a : ℝ) + (l : ℝ) * (b : ℝ), by
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr l.property.2) a.property.1)
      (mul_nonneg l.property.1 b.property.1), ?_⟩
    have h₀ := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr l.property.2)
    have h₁ := mul_le_mul_of_nonneg_left b.property.2 l.property.1
    linarith⟩

@[simp]
theorem chordIntervalLerp_start (a b : ChordInterval) :
    chordIntervalLerp a chordStart b = a := by
  apply Subtype.ext
  simp [chordIntervalLerp]

@[simp]
theorem chordIntervalLerp_finish (a b : ChordInterval) :
    chordIntervalLerp a chordFinish b = b := by
  apply Subtype.ext
  simp [chordIntervalLerp]

/-- Any affine interpolation between two interior points remains interior. -/
theorem chordIntervalLerp_val_mem_Ioo {a b : ChordInterval} (l : ChordInterval)
    (ha : (a : ℝ) ∈ Ioo 0 1) (hb : (b : ℝ) ∈ Ioo 0 1) :
    (chordIntervalLerp a l b : ℝ) ∈ Ioo 0 1 := by
  obtain ⟨hl₀, hl₁⟩ := l.property
  have hlow : 0 < (1 - (l : ℝ)) * (a : ℝ) + (l : ℝ) * (b : ℝ) := by
    by_cases hl : (l : ℝ) = 0
    · simpa only [hl, sub_zero, one_mul, zero_mul, add_zero] using ha.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl₁) ha.1.le)
        (mul_pos (lt_of_le_of_ne hl₀ (Ne.symm hl)) hb.1)
  have hhigh : 0 < (1 - (l : ℝ)) * (1 - (a : ℝ)) + (l : ℝ) * (1 - (b : ℝ)) := by
    by_cases hl : (l : ℝ) = 0
    · simpa only [hl, sub_zero, one_mul, zero_mul, add_zero] using sub_pos.mpr ha.2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl₁) (sub_nonneg.mpr ha.2.le))
        (mul_pos (lt_of_le_of_ne hl₀ (Ne.symm hl)) (sub_pos.mpr hb.2))
  exact ⟨hlow, by dsimp only [chordIntervalLerp]; nlinarith only [hhigh]⟩

theorem continuous_chordIntervalLerp {K : Type*} [TopologicalSpace K]
    {a l b : K → ChordInterval} (ha : Continuous a) (hl : Continuous l) (hb : Continuous b) :
    Continuous (fun q ↦ chordIntervalLerp (a q) (l q) (b q)) := by
  apply Continuous.subtype_mk
  change Continuous (fun q ↦ (1 - (l q : ℝ)) * (a q : ℝ) + (l q : ℝ) * (b q : ℝ))
  exact ((continuous_const.sub (continuous_subtype_val.comp hl)).mul
    (continuous_subtype_val.comp ha)).add ((continuous_subtype_val.comp hl).mul
      (continuous_subtype_val.comp hb))

end JainFirst.Floer.V4
