module

public import JainFirst.Native.StripAnalysis.StripScalarAdjointCount
public import JainFirst.Native.StripAnalysis.StripScalarWeightGap
public import JainFirst.Native.StripAnalysis.StripScalarAngleConverse

/-! The signed modal-count formula for the actual weighted scalar strip index. -/

public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false

local notation "J" => scalarStripComplexStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On the actual flat-trace growing W¹⁴ completion, the first-order strip
operator with a smooth scalar potential constant on both ends has index
given by the forward count minus the reverse count whenever the weight
is strictly inside both modal gaps. -/
theorem fredholm_index_scalarStripOperator_of_weight_gap
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {R left right δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    (hLeftGap : ∀ k : ℤ, δ < |scalarStripModeRate k + left|)
    (hRightGap : ∀ k : ℤ, δ < |scalarStripModeRate k + right|) :
    (scalarStripOperator q δ 4).IsFredholm ∧
      (scalarStripOperator q δ 4).index =
        (Nat.card (scalarStripForwardModes left right) : ℤ) -
          (Nat.card (scalarStripReverseModes left right) : ℤ) := by
  have hFred := isFredholm_scalarStripOperator_of_weight_gap q hq hR hδ
    (fun s hs ↦ hleft s hs.le) (fun s hs ↦ hright s hs.le) hLeftGap hRightGap
  refine ⟨hFred, ?_⟩
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    finrank_ker_scalarStripOperator q hq hδ hleft hright hLeftGap hRightGap,
    finrank_coker_eq_dualAnnihilator q δ hFred,
    finrank_dualAnnihilator_scalarStripOperator q hq hδ hR hleft hright hLeftGap hRightGap]

/-- The original constant-principal operator on the literal moving
real/rotating-line boundary trace completion has the signed modal-count index
at every weight strictly within the two scalar end gaps. -/
theorem fredholm_index_scalarStripAngled_of_weight_gap
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {R left right δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    (hLeftGap : ∀ k : ℤ, δ < |scalarStripModeRate k + left|)
    (hRightGap : ∀ k : ℤ, δ < |scalarStripModeRate k + right|) :
    (stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).IsFredholm ∧
      (stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).index =
        (Nat.card (scalarStripForwardModes left right) : ℤ) -
          (Nat.card (scalarStripReverseModes left right) : ℤ) := by
  obtain ⟨hf, hi⟩ := fredholm_index_scalarStripOperator_of_weight_gap q hq hR hδ
    hleft hright hLeftGap hRightGap
  have hl : ∀ s < -R, q s = left := fun s hs ↦ hleft s hs.le
  have hr : ∀ s > R, q s = right := fun s hs ↦ hright s hs.le
  have hp := isFredholm_scalarStripAngled_of_operator q hq hδ hl hr hf
  exact ⟨hp, (fredholm_index_scalarStripAngled_eq_operator q hq hδ hl hr hp).2.symm.trans hi⟩

end JainFirst.Native.StripAnalysis

