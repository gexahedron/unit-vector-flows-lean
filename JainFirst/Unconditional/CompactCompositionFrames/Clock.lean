module

public import JainFirst.Unconditional.CompactCompositionError.RoundTrip
public import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound

/-! The coefficient argument reads the three disjoint transition windows at a fixed separation. The physical maps keep their original coordinates. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames


/-- Saturation at the two ends of the clock. -/
theorem clip_bounds (s : ℝ) : continuationBoundedLength 1 s ∈ Icc (-2 : ℝ) 2 := by
  have h (x : ℝ) : continuationLengthBoundRight 1 x ≤ 2 := by
    unfold continuationLengthBoundRight
    by_cases hx : 2 ≤ x
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      linarith
    · have h' := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (x - 1))
        (show 0 ≤ 1 + 1 - x by linarith)
      linarith
  unfold continuationBoundedLength
  refine ⟨neg_le_neg (h _),?_⟩
  generalize he : continuationLengthBoundRight 1 s = y
  have hy : y ≤ 2 := he ▸ h s
  unfold continuationLengthBoundRight
  by_cases hm : -2 ≤ y
  · have h' := mul_nonneg (Real.smoothTransition.nonneg (-y - 1))
      (show 0 ≤ 1 + 1 - -y by linarith)
    linarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith

theorem clip_left {s : ℝ} (hs : s ≤ -2) : continuationBoundedLength 1 s = -2 := by
  convert continuationBoundedLength_left_const (zero_le_one : (0 : ℝ) ≤ 1)
    (by linarith : s ≤ -(1+1)) using 1
  norm_num

theorem clip_right {s : ℝ} (hs : 2 ≤ s) : continuationBoundedLength 1 s = 2 := by
  convert continuationBoundedLength_right_const (zero_le_one : (0 : ℝ) ≤ 1)
    (by linarith : 1+1 ≤ s) using 1
  norm_num

def coefficientLength (T s : ℝ) : ℝ :=
  continuationBoundedLength 1 (s + T) + continuationBoundedLength 1 s +
    continuationBoundedLength 1 (s - T)

theorem coefficientLength_left {T s : ℝ} (hT : 4 ≤ T) (hs : s ≤ -2) :
    coefficientLength T s = continuationBoundedLength 1 (s+T) - 4 := by
  rw [coefficientLength,clip_left hs,clip_left (show s-T ≤ -2 by linarith)]
  ring

theorem coefficientLength_right {T s : ℝ} (hT : 4 ≤ T) (hs : 2 ≤ s) :
    coefficientLength T s = continuationBoundedLength 1 (s-T) + 4 := by
  rw [coefficientLength,clip_right (show 2 ≤ s+T by linarith),clip_right hs]
  ring

theorem coefficientLength_middle {T s : ℝ} (hT : 4 ≤ T) (hs : s ∈ Icc (-2 : ℝ) 2) :
    coefficientLength T s = continuationBoundedLength 1 s := by
  rw [coefficientLength,clip_right (show 2 ≤ s+T by linarith [hs.1]),
    clip_left (show s-T ≤ -2 by linarith [hs.2])]
  ring

theorem coefficientLength_range (T s : ℝ) :
    coefficientLength T s ∈ Icc (-6 : ℝ) 6 := by
  unfold coefficientLength
  obtain ⟨ha,hb⟩ := clip_bounds (s+T)
  obtain ⟨hc,hd⟩ := clip_bounds s
  obtain ⟨he,hf⟩ := clip_bounds (s-T)
  constructor <;> linarith

end JainFirst.Unconditional.CompactCompositionFrames
