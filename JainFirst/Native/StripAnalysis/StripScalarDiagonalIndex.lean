module

public import JainFirst.Native.StripAnalysis.StripPiIndex
public import JainFirst.Native.StripAnalysis.StripScalarIndexParity
import all JainFirst.Native.StripAnalysis.StripScalarWeightGap
import Mathlib.Algebra.Group.Int.Even

/-! Index and oriented endpoint parity of the actual finite diagonal strip. -/

public noncomputable section

open Set
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι]

local notation "J" => scalarStripComplexStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual complex multiplication operator on the finite product model. -/
abbrev scalarStripDiagonalPrincipal : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.piMap (fun _ : ι ↦ J)

/-- The actual real lower and componentwise rotating upper trace planes. -/
abbrev scalarStripDiagonalPlanes (q : ι → ℝ →ᵇ ℝ) : Bool → ℝ → Submodule ℝ (ι → ℂ) :=
  stripPiPlanes (fun i ↦ scalarStripAngledPlanes (q i))

private theorem even_sum_iff_pos_prod (n : ι → ℤ) (a : ι → ℝ)
    (hA : ∀ i, a i ≠ 0) (hSign : ∀ i, Even (n i) ↔ 0 < a i) :
    Even (∑ i, n i) ↔ 0 < ∏ i, a i := by
  classical
  have h (s : Finset ι) : Even (∑ i ∈ s, n i) ↔ 0 < ∏ i ∈ s, a i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hP : (∏ j ∈ s, a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA j
      have hNeg₁ : a i < 0 ↔ ¬ 0 < a i := ⟨fun h ↦ not_lt_of_gt h,
        fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (hA i)⟩
      have hNeg₂ : (∏ j ∈ s, a j) < 0 ↔ ¬ 0 < ∏ j ∈ s, a j :=
        ⟨fun h ↦ not_lt_of_gt h, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hP⟩
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Int.even_add, hSign i, ih, mul_pos_iff,
        hNeg₁, hNeg₂]
      tauto
  exact h Finset.univ

/-- The finite diagonal constant-principal strip has the actual sum index
at all weights strictly inside every end gap. Its parity is given by the two
oriented endpoint determinant signs. -/
theorem fredholm_index_scalarStripDiagonal_of_weight_gap
    (q : ι → ℝ →ᵇ ℝ) (hq : ∀ i, ContDiff ℝ ∞ (q i : ℝ → ℝ))
    (left right : ι → ℝ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hleft : ∀ i, ∀ s ≤ -R, q i s = left i)
    (hright : ∀ i, ∀ s ≥ R, q i s = right i)
    (hLeftGap : ∀ (i : ι) (k : ℤ), δ < |scalarStripModeRate k + left i|)
    (hRightGap : ∀ (i : ι) (k : ℤ), δ < |scalarStripModeRate k + right i|) :
    let D := stripConstantPrincipal scalarStripDiagonalPrincipal δ (scalarStripDiagonalPlanes q) 4
    D.IsFredholm ∧ D.index = ∑ i, (⌊-left i / Real.pi⌋ - ⌊-right i / Real.pi⌋) ∧
      (Even D.index ↔ 0 < (∏ i, Real.sin (left i)) * (∏ i, Real.sin (right i))) := by
  classical
  let D := stripConstantPrincipal scalarStripDiagonalPrincipal δ (scalarStripDiagonalPlanes q) 4
  let d (i : ι) := stripConstantPrincipal J δ (scalarStripAngledPlanes (q i)) 4
  have hF (i : ι) : (d i).IsFredholm :=
    (fredholm_index_scalarStripAngled_of_weight_gap (q i) (hq i) hR hδ
      (hleft i) (hright i) (hLeftGap i) (hRightGap i)).1
  obtain ⟨hD, hI⟩ := fredholm_index_stripConstantPrincipal_piMap δ
    (fun i ↦ scalarStripAngledPlanes (q i)) (fun _ : ι ↦ J) 4 hF
  change D.IsFredholm ∧ D.index = _ ∧ _
  refine ⟨hD, hI.trans ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    exact index_scalarStripAngled_eq_floor_sub (q i) (hq i) hR hδ
      (hleft i) (hright i) (hLeftGap i) (hRightGap i)
  · change D.index = ∑ i, (d i).index at hI
    rw [hI, ← Finset.prod_mul_distrib]
    apply even_sum_iff_pos_prod
    · intro i
      exact mul_ne_zero
        (by simpa using sin_ne_zero_of_scalarStripMode_gap (c := 0) (hLeftGap i) (by simpa using hδ))
        (by simpa using sin_ne_zero_of_scalarStripMode_gap (c := 0) (hRightGap i) (by simpa using hδ))
    · intro i
      exact even_index_scalarStripAngled_iff_sin_mul_pos (q i) (hq i) hR hδ
        (hleft i) (hright i) (hLeftGap i) (hRightGap i)

end JainFirst.Native.StripAnalysis

