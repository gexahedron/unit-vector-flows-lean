module

public import JainFirst.Pairwise.NativeScalarGauge
public import JainFirst.Native.StripAnalysis.StripScalarCrossingIndex

/-! # The tangent strip operator of the two balanced gradient arcs -/

public noncomputable section

open Function
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise

open Native.StripAnalysis Simplification14

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On both arcs the tangent potential is `a * tanh (a * s)`. At sufficiently
small weights its actual completed scalar operator is onto and has index one. -/
theorem balancedTangent_regular {a : ℝ} (ha : 0 < a) (hπ : 2 * a ≤ Real.pi) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < η →
      (scalarStripOperator (balancedPotentialBCF a ha.le) δ 4).IsFredholm ∧
      Surjective (scalarStripOperator (balancedPotentialBCF a ha.le) δ 4) ∧
      (scalarStripOperator (balancedPotentialBCF a ha.le) δ 4).index = 1 := by
  let q := scalarStripCrossingPotential a ha.le
  have hs : ContDiff ℝ ∞ (q : ℝ → ℝ) := contDiff_scalarStripCrossing a
  have hb : ∀ s, |q s| ≤ a := fun s ↦ by
    change |scalarStripCrossingPotential a ha.le s| ≤ a
    rw [scalarStripCrossingPotential_apply, ← Real.norm_eq_abs]
    exact norm_scalarStripCrossing_le ha.le s
  have hl : ∀ s ≤ -1, q s = -a := fun _ h ↦ scalarStripCrossing_left a h
  have hr : ∀ s ≥ 1, q s = a := fun _ h ↦ scalarStripCrossing_right a h
  obtain ⟨η, hη, hcross⟩ := exists_smallWeight_fredholm_index_scalarStripCrossing ha hπ
  refine ⟨min η a, lt_min hη ha, fun δ hδ hsmall ↦ ?_⟩
  obtain ⟨hηδ, haδ⟩ := lt_min_iff.mp hsmall
  obtain ⟨hP, hPi⟩ := hcross δ hδ hηδ
  obtain ⟨hD, hDi⟩ := fredholm_index_scalarStripAngled_eq_operator q hs hδ
    (R := 1) (fun s h ↦ hl s h.le) (fun s h ↦ hr s h.le) hP
  obtain ⟨hF, hI⟩ := native_crossingGauge_fredholm_index ha.le hs hb hl hr δ 4 hD
  refine ⟨hF, (native_crossingGauge_surjective_iff ha.le hs hb hl hr δ 4).2
    (surjective_scalarStripCrossing_of_isFredholm ha hπ haδ hD), ?_⟩
  rw [ContinuousLinearMap.index_def, hI, ← ContinuousLinearMap.index_def]
  exact hDi.trans hPi

end JainFirst.Pairwise
