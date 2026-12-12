module

public import JainFirst.Pairwise.NativeRelativeContinuationScale
import Mathlib.Tactic.Linarith

/-!
# Bounded representatives of the three strip arguments

The original source point, both translates and the neck are represented
in one bounded box. The agreements hold on neighbourhoods, also after
a real displacement. The exponential is kept exactly as a scalar
multiple of the fixed relative parameter.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Two arguments agree exactly or belong to the same constant tail. -/
def SameProfile (x y : ℝ) : Prop :=
  x = y ∨ (x ≤ 0 ∧ y ≤ 0) ∨ (1 ≤ x ∧ 1 ≤ y)

theorem SameProfile.transition {x y : ℝ} (h : SameProfile x y) :
    Real.smoothTransition x = Real.smoothTransition y := by
  rcases h with h | h | h
  · rw [h]
  · rw [Real.smoothTransition.zero_of_nonpos h.1, Real.smoothTransition.zero_of_nonpos h.2]
  · rw [Real.smoothTransition.one_of_one_le h.1, Real.smoothTransition.one_of_one_le h.2]

/-- Leave room for a simultaneous source translation and neck increment. -/
def Buffered (x y : ℝ) : Prop :=
  x = y ∨ (x ≤ -2 ∧ y ≤ -2) ∨ (3 ≤ x ∧ 3 ≤ y)

theorem Buffered.shift {x y d : ℝ} (h : Buffered x y) (hd : d ∈ Icc (-2 : ℝ) 2) :
    SameProfile (x+d) (y+d) := by
  rcases h with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl ⟨by linarith [h.1,hd.2],by linarith [h.2,hd.2]⟩)
  · exact Or.inr (Or.inr ⟨by linarith [h.1,hd.1],by linarith [h.2,hd.1]⟩)

/-- The four coordinates to which the unshifted and translated
profiles, the boundary clock and both neck gates are applied. -/
def Represents (T s U z : ℝ) : Prop :=
  U ≤ T ∧ Buffered T U ∧ Buffered s z ∧ Buffered (s+T) (z+U) ∧ Buffered (s-T) (z-U)

/-- Choose the same bounded coordinates for a whole neighbourhood of
the source point, including every increment of absolute value at most one. -/
theorem exists_representative {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    ∃ U ∈ Icc (0 : ℝ) 8, ∃ z ∈ Icc (-11 : ℝ) 11, Represents T s U z := by
  by_cases h : T ≤ 8
  · refine ⟨T,⟨hT,h⟩,?_⟩
    by_cases hl : s ≤ -11
    · refine ⟨-11,⟨le_rfl,by norm_num⟩,le_rfl,Or.inl rfl,?_⟩
      exact ⟨Or.inr (Or.inl ⟨by linarith,by norm_num⟩),
        Or.inr (Or.inl ⟨by linarith,by linarith⟩),Or.inr (Or.inl ⟨by linarith,by linarith⟩)⟩
    by_cases hr : 11 ≤ s
    · refine ⟨11,⟨by norm_num,le_rfl⟩,le_rfl,Or.inl rfl,?_⟩
      exact ⟨Or.inr (Or.inr ⟨by linarith,by norm_num⟩),
        Or.inr (Or.inr ⟨by linarith,by linarith⟩),Or.inr (Or.inr ⟨by linarith,by linarith⟩)⟩
    exact ⟨s,⟨by linarith,by linarith⟩,le_rfl,Or.inl rfl,
      Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
  have h8 : 8 ≤ T := by linarith
  have ht : Buffered T 8 := Or.inr (Or.inr ⟨by linarith,by norm_num⟩)
  refine ⟨8,⟨by norm_num,le_rfl⟩,?_⟩
  by_cases hl : s ≤ -3
  · by_cases hlo : s+T ≤ -3
    · refine ⟨-11,⟨le_rfl,by norm_num⟩,h8,ht,?_⟩
      exact ⟨Or.inr (Or.inl ⟨by linarith,by norm_num⟩),Or.inr (Or.inl ⟨by linarith,by norm_num⟩),
        Or.inr (Or.inl ⟨by linarith,by norm_num⟩)⟩
    by_cases hhi : 5 ≤ s+T
    · refine ⟨-3,⟨by norm_num,by norm_num⟩,h8,ht,?_⟩
      exact ⟨Or.inr (Or.inl ⟨by linarith,by norm_num⟩),Or.inr (Or.inr ⟨by linarith,by norm_num⟩),
        Or.inr (Or.inl ⟨by linarith,by norm_num⟩)⟩
    refine ⟨s+T-8,⟨by linarith,by linarith⟩,h8,ht,?_⟩
    exact ⟨Or.inr (Or.inl ⟨by linarith,by linarith⟩),Or.inl (by linarith),
      Or.inr (Or.inl ⟨by linarith,by linarith⟩)⟩
  by_cases hr : 3 ≤ s
  · by_cases hlo : s-T ≤ -5
    · refine ⟨3,⟨by norm_num,by norm_num⟩,h8,ht,?_⟩
      exact ⟨Or.inr (Or.inr ⟨hr,le_rfl⟩),Or.inr (Or.inr ⟨by linarith,by norm_num⟩),
        Or.inr (Or.inl ⟨by linarith,by norm_num⟩)⟩
    by_cases hhi : 3 ≤ s-T
    · refine ⟨11,⟨by norm_num,le_rfl⟩,h8,ht,?_⟩
      exact ⟨Or.inr (Or.inr ⟨hr,by norm_num⟩),Or.inr (Or.inr ⟨by linarith,by norm_num⟩),
        Or.inr (Or.inr ⟨hhi,by norm_num⟩)⟩
    refine ⟨s-T+8,⟨by linarith,by linarith⟩,h8,ht,?_⟩
    exact ⟨Or.inr (Or.inr ⟨hr,by linarith⟩),Or.inr (Or.inr ⟨by linarith,by linarith⟩),
      Or.inl (by linarith)⟩
  refine ⟨s,⟨by linarith,by linarith⟩,h8,ht,Or.inl rfl,?_⟩
  exact ⟨Or.inr (Or.inr ⟨by linarith,by linarith⟩),Or.inr (Or.inl ⟨by linarith,by linarith⟩)⟩

/-- Equality of the actual scale on the entire displaced interval. -/
theorem Represents.scale {T s U z σ : ℝ} (h : Represents T s U z)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    relativeScale (T+σ) = relativeScale (U+σ) * Real.exp (U-T) := by
  have hg := (h.2.1.shift (d := σ) ⟨by linarith [hσ.1],by linarith [hσ.2]⟩).transition
  rw [relativeScale,relativeScale,hg,mul_assoc,← Real.exp_add]
  congr 2
  linarith

end JainFirst.Unconditional.HomotopyFibreCoefficient
