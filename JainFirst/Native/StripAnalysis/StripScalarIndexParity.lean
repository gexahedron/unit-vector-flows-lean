module

public import JainFirst.Native.StripAnalysis.StripScalarIndex
public import JainFirst.Native.StripAnalysis.StripScalarModalParity

/-! The actual scalar index in terms of the two end angles and their signs. -/

public noncomputable section

open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false

local notation "J" => scalarStripComplexStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem scalarMode_nonzero_of_gap {δ s : ℝ} (hδ : 0 ≤ δ)
    (hGap : ∀ k : ℤ, δ < |scalarStripModeRate k + s|) :
    ∀ k : ℤ, scalarStripModeRate k + s ≠ 0 := by
  intro k hk
  have h := hGap k
  rw [hk, abs_zero] at h
  exact h.not_ge hδ

/-- The actual weighted scalar physical index is the difference between
the two integer cutoffs for the constant end angles. -/
theorem index_scalarStripAngled_eq_floor_sub
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {R left right δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    (hLeftGap : ∀ k : ℤ, δ < |scalarStripModeRate k + left|)
    (hRightGap : ∀ k : ℤ, δ < |scalarStripModeRate k + right|) :
    (stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).index =
      ⌊-left / Real.pi⌋ - ⌊-right / Real.pi⌋ := by
  exact (fredholm_index_scalarStripAngled_of_weight_gap q hq hR hδ
    hleft hright hLeftGap hRightGap).2.trans (scalarStripModalCount_eq_floor_sub left right
      (scalarMode_nonzero_of_gap hδ hLeftGap) (scalarMode_nonzero_of_gap hδ hRightGap))

/-- Parity of the true weighted scalar physical index is determined by
whether the two oriented end determinants have the same sign. -/
theorem even_index_scalarStripAngled_iff_sin_mul_pos
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {R left right δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    (hLeftGap : ∀ k : ℤ, δ < |scalarStripModeRate k + left|)
    (hRightGap : ∀ k : ℤ, δ < |scalarStripModeRate k + right|) :
    Even ((stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).index) ↔
      0 < Real.sin left * Real.sin right := by
  rw [(fredholm_index_scalarStripAngled_of_weight_gap q hq hR hδ hleft hright hLeftGap hRightGap).2]
  exact even_scalarStripModalCount_iff_sin_mul_pos left right
    (scalarMode_nonzero_of_gap hδ hLeftGap) (scalarMode_nonzero_of_gap hδ hRightGap)

end JainFirst.Native.StripAnalysis

