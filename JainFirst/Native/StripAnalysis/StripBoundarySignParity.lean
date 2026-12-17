module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-! The oriented intersection signs give the chord grading in `ZMod 2`. -/

public noncomputable section

namespace JainFirst.Native.StripAnalysis

/-- Positive orientation has degree zero and negative orientation has degree one. -/
def orientedIntersectionDegree (a : ℝ) : ZMod 2 := if 0 < a then 0 else 1

private theorem zmod_two_eq_of_zero_iff {a b : ZMod 2} (h : a = 0 ↔ b = 0) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact False.elim ((show (1 : ZMod 2) ≠ 0 by decide) (h.mp rfl))
  · exact False.elim ((show (1 : ZMod 2) ≠ 0 by decide) (h.mpr rfl))
  · rfl

/-- For two nonzero ordered intersection determinants, the index parity is the
difference of their actual oriented signs, expressed in `ZMod 2`. -/
theorem index_parity_eq_orientedIntersectionDegree_sub {a b : ℝ} {i : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hi : Even i ↔ 0 < a * b) :
    (i : ZMod 2) = orientedIntersectionDegree a - orientedIntersectionDegree b := by
  apply zmod_two_eq_of_zero_iff
  rw [ZMod.intCast_eq_zero_iff_even, hi]
  by_cases hA : 0 < a
  · by_cases hB : 0 < b
    · simp [orientedIntersectionDegree, hA, hB, mul_pos hA hB]
    · have hB' : b < 0 := (lt_or_gt_of_ne hb).resolve_right hB
      simp [orientedIntersectionDegree, hA, hB, not_lt_of_gt (mul_neg_of_pos_of_neg hA hB')]
  · have hA' : a < 0 := (lt_or_gt_of_ne ha).resolve_right hA
    by_cases hB : 0 < b
    · simp [orientedIntersectionDegree, hA, hB, not_lt_of_gt (mul_neg_of_neg_of_pos hA' hB)]
    · have hB' : b < 0 := (lt_or_gt_of_ne hb).resolve_right hB
      simp [orientedIntersectionDegree, hA, hB, mul_pos_of_neg_of_neg hA' hB']

end JainFirst.Native.StripAnalysis

