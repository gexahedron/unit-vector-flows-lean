module

public import JainFirst.MaslovTwoEvaluationCompactness
public import JainFirst.Floer.MinimalDiscSimplicity

/-!
# Per-factor disc positivity from the actual monotonicity identity

The geometric area-gap theorem makes every nonconstant disc have positive area.
Together with the integral-to-Maslov identity, this proves nonnegativity and the
index-zero constancy statement needed for products. The identity concerns the
actual disc integral, rather than only a homomorphism on relative homology.

The imported simplicity file supplies only the proved zero-area lemma for a
constant disc. No simplicity or comparison-region hypothesis is used here.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

/-- For a compact monotone pair, factor indices are nonnegative and vanish exactly
on constant discs. The remaining application input is the actual integral-to-Maslov
identity, besides tameness and the compact embedded Lagrangian hypotheses. -/
theorem HolomorphicDisc.maslov_nonneg_and_zero_iff_constant
    (hL : hform.IsLagrangianEmbedding I' j) {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Tames J) {τ : ℝ} (hτ : 0 < τ) (μ : DiscClass (range j) →+ ℤ)
    (harea : ∀ v : HolomorphicDisc I (range j) J,
      v.val.area form = τ * (μ v.val.relClass : ℝ))
    (u : HolomorphicDisc I (range j) J) :
    0 ≤ μ u.val.relClass ∧ (μ u.val.relClass = 0 ↔ ¬ u.val.Nonconstant) := by
  by_cases hnc : u.val.Nonconstant
  · obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap hJ hL
    have hpos : 0 < u.val.area form := hε.trans_le (u.le_area_of_gap hgap hnc)
    have hμR : 0 < (μ u.val.relClass : ℝ) := by
      rw [harea u] at hpos
      exact pos_of_mul_pos_right hpos hτ.le
    have hμ : 0 < μ u.val.relClass := by exact_mod_cast hμR
    exact ⟨hμ.le, iff_of_false (ne_of_gt hμ) (not_not.mpr hnc)⟩
  · have ha : τ * (μ u.val.relClass : ℝ) = 0 :=
      (harea u).symm.trans (u.val.area_eq_zero_of_not_nonconstant hnc)
    have hμR : (μ u.val.relClass : ℝ) = 0 :=
      (mul_eq_zero.1 ha).resolve_left hτ.ne'
    have hμ : μ u.val.relClass = 0 := by exact_mod_cast hμR
    exact ⟨hμ.ge, iff_of_true hμ hnc⟩

end JainFirst.Floer
