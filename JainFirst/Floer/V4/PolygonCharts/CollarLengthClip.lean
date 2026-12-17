module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth longitudinal clipping of a half-strip, preserving its time
coordinate. The profile is identity before the window and constant beyond it. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace JainFirst.Floer

/-- Smoothly replace large positive lengths by the fixed length one step past the cutoff. -/
def positiveCollarLengthClip (R s : ℝ) : ℝ :=
  s + Real.smoothTransition (s - R) * (R + 1 - s)

theorem contDiff_positiveCollarLengthClip (R : ℝ) :
    ContDiff ℝ ∞ (positiveCollarLengthClip R) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))

theorem positiveCollarLengthClip_eq_self {R s : ℝ} (hs : s ≤ R) :
    positiveCollarLengthClip R s = s := by
  rw [positiveCollarLengthClip, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs), zero_mul, add_zero]

theorem positiveCollarLengthClip_eq_cap {R s : ℝ} (hs : R + 1 ≤ s) :
    positiveCollarLengthClip R s = R + 1 := by
  rw [positiveCollarLengthClip, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

theorem positiveCollarLengthClip_bounds {R s : ℝ} (hs : R ≤ s) :
    R ≤ positiveCollarLengthClip R s ∧ positiveCollarLengthClip R s ≤ R + 1 := by
  by_cases hfar : R + 1 ≤ s
  · rw [positiveCollarLengthClip_eq_cap hfar]
    constructor <;> linarith
  have hsmall : 0 ≤ R + 1 - s := by linarith
  have hχ := Real.smoothTransition.nonneg (s - R)
  have hχ₁ := Real.smoothTransition.le_one (s - R)
  constructor
  · exact hs.trans (le_add_of_nonneg_right (mul_nonneg hχ hsmall))
  · have h := mul_le_mul_of_nonneg_right hχ₁ hsmall
    rw [one_mul] at h
    unfold positiveCollarLengthClip
    linarith

/-- The same clip for an actual positive input or negative output coordinate. -/
def collarLengthClip (out : Bool) (R s : ℝ) : ℝ :=
  if out then -positiveCollarLengthClip R (-s) else positiveCollarLengthClip R s

theorem contDiff_collarLengthClip (out : Bool) (R : ℝ) :
    ContDiff ℝ ∞ (collarLengthClip out R) := by
  cases out
  · exact contDiff_positiveCollarLengthClip R
  · exact ((contDiff_positiveCollarLengthClip R).comp contDiff_id.neg).neg

theorem collarLengthClip_eq_self {out : Bool} {R s : ℝ}
    (hs : if out then -R ≤ s else s ≤ R) : collarLengthClip out R s = s := by
  cases out
  · exact positiveCollarLengthClip_eq_self hs
  · have hn : -s ≤ R := by linarith only [show -R ≤ s from hs]
    simp [collarLengthClip, positiveCollarLengthClip_eq_self hn]

theorem collarLengthClip_eq_cap {out : Bool} {R s : ℝ}
    (hs : if out then s ≤ -(R + 1) else R + 1 ≤ s) :
    collarLengthClip out R s = if out then -(R + 1) else R + 1 := by
  cases out
  · exact positiveCollarLengthClip_eq_cap hs
  · have hn : R + 1 ≤ -s := by linarith only [show s ≤ -(R + 1) from hs]
    simp [collarLengthClip, positiveCollarLengthClip_eq_cap hn]

theorem collarLengthClip_bounds {out : Bool} {R s : ℝ}
    (hs : if out then s ≤ -R else R ≤ s) :
    if out then -(R + 1) ≤ collarLengthClip out R s ∧ collarLengthClip out R s ≤ -R
      else R ≤ collarLengthClip out R s ∧ collarLengthClip out R s ≤ R + 1 := by
  cases out
  · exact positiveCollarLengthClip_bounds hs
  · have hn : R ≤ -s := by linarith only [show s ≤ -R from hs]
    obtain ⟨hl, hu⟩ := positiveCollarLengthClip_bounds hn
    change -(R + 1) ≤ -positiveCollarLengthClip R (-s) ∧
      -positiveCollarLengthClip R (-s) ≤ -R
    exact ⟨by linarith, by linarith⟩

end JainFirst.Floer
