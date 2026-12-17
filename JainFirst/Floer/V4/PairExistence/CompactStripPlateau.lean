module

public import JainFirst.Floer.V4.PairExistence.StripParameterInverse
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth longitudinal plateau in the compact interval

The plateau takes the two ends to finite interior parameters and is the
identity on the middle interval. Each transition stays between the
original parameter and the adjacent endpoint of the middle interval.
-/

public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- Smoothly stop the compact horizontal coordinate at two interior levels. -/
def compactStripPlateau (a b r : ℝ) : ℝ :=
  r + Real.smoothTransition ((a - r) / (a / 2)) * (a - r) +
    Real.smoothTransition ((r - b) / ((1 - b) / 2)) * (b - r)

theorem contDiff_compactStripPlateau {n : ℕ∞} (a b : ℝ) :
    ContDiff ℝ n (compactStripPlateau a b) := by
  unfold compactStripPlateau
  fun_prop

theorem compactStripPlateau_eq_of_mem_middle {a b r : ℝ} (ha : 0 < a) (hb : b < 1)
    (h₀ : a ≤ r) (h₁ : r ≤ b) :
    compactStripPlateau a b r = r := by
  unfold compactStripPlateau
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h₀) (by positivity)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h₁) (by positivity))]
  ring

theorem compactStripPlateau_mem_lower {a b r : ℝ} (hab : a ≤ b) (hb : b < 1)
    (hr : r ≤ a) :
    compactStripPlateau a b r ∈ Icc r a := by
  unfold compactStripPlateau
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hr.trans hab)) (by positivity)), zero_mul, add_zero]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hr))
  · have h := mul_le_mul_of_nonneg_right
      (Real.smoothTransition.le_one ((a - r) / (a / 2))) (sub_nonneg.mpr hr)
    linarith

theorem compactStripPlateau_mem_upper {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : b ≤ r) :
    compactStripPlateau a b r ∈ Icc b r := by
  unfold compactStripPlateau
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hab.trans hr)) (by positivity)), zero_mul, add_zero]
  constructor
  · have h := mul_le_mul_of_nonpos_right
      (Real.smoothTransition.le_one ((r - b) / ((1 - b) / 2))) (sub_nonpos.mpr hr)
    linarith
  · exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (sub_nonpos.mpr hr))

theorem compactStripPlateau_eq_lower {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hr : r ≤ a / 2) :
    compactStripPlateau a b r = a := by
  have h' : r ≤ b := by linarith
  unfold compactStripPlateau
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h') (by positivity))]
  ring

theorem compactStripPlateau_eq_upper {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hr : (1 + b) / 2 ≤ r) :
    compactStripPlateau a b r = b := by
  have h' : a ≤ r := by linarith
  unfold compactStripPlateau
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h') (by positivity)),
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))]
  ring

/-- The compactified reference coordinate is always finite, including on
both vertical sides of the compactified strip. -/
theorem compactStripPlateau_mem_Ioo {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    : compactStripPlateau a b r ∈ Ioo 0 1 := by
  by_cases hl : r ≤ a / 2
  · rw [compactStripPlateau_eq_lower ha hab hb hl]
    exact ⟨ha, hab.trans_lt hb⟩
  by_cases hu : (1 + b) / 2 ≤ r
  · rw [compactStripPlateau_eq_upper ha hab hb hu]
    exact ⟨ha.trans_le hab, hb⟩
  by_cases ha' : r ≤ a
  · obtain ⟨h₀, h₁⟩ := compactStripPlateau_mem_lower hab hb ha'
    exact ⟨lt_of_lt_of_le (by linarith) h₀, h₁.trans_lt (hab.trans_lt hb)⟩
  by_cases hb' : b ≤ r
  · obtain ⟨h₀, h₁⟩ := compactStripPlateau_mem_upper ha hab hb'
    exact ⟨(ha.trans_le hab).trans_le h₀, lt_of_le_of_lt h₁ (by linarith)⟩
  rw [compactStripPlateau_eq_of_mem_middle ha hb (le_of_not_ge ha') (le_of_not_ge hb')]
  exact ⟨ha.trans_le (le_of_not_ge ha'), (le_of_not_ge hb').trans_lt hb⟩

/-- The plateau is a continuous self-map of the compact interval. -/
def chordIntervalPlateau (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (r : ChordInterval) : ChordInterval :=
  ⟨compactStripPlateau a b r, Ioo_subset_Icc_self (compactStripPlateau_mem_Ioo ha hab hb)⟩

theorem continuous_chordIntervalPlateau {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Continuous (chordIntervalPlateau a b ha hab hb) :=
  ((contDiff_compactStripPlateau (n := 0) a b).continuous.comp continuous_subtype_val).subtype_mk _

end JainFirst.Floer.V4
