module

public import JainFirst.NativeInterface.PolygonCompactValueBound
public import JainFirst.NativeInterface.PolygonEndValueBound
public import JainFirst.NativeInterface.V2.PolygonCompactEndCore

/-! One true Morrey estimate on the originally declared polygon completion,
with its cylindrical weights and actual end geometry. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Uniform pointwise value control on the actual punctured closed surface. -/
theorem exists_enorm_le_polygon_weightedJet (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds D S δ)
    {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {ξ : ℂ → V}, ContDiffOn ℝ 1 ξ d.surface →
      AEStronglyMeasurable (weightedJet S d ξ) S.measure → ∀ w ∈ d.surface,
      ‖ξ w‖ₑ ≤ C * eLpNorm (weightedJet S d ξ) p S.measure := by
  obtain ⟨K, hK, hKd, hCover⟩ := V2.exists_compact_core_of_stripEnds d D.endChart 1 (by norm_num)
  obtain ⟨A, hA⟩ := exists_enorm_le_polygonCompact_weightedJet (V := V) hS hK hKd hp
  obtain ⟨B, hB⟩ := exists_enorm_le_polygonEnd_weightedJet (V := V) D hS hδ hC hp
  refine ⟨max A B, fun {ξ} hξ hM w hw ↦ ?_⟩
  by_cases hwK : w ∈ K
  · exact (hA hξ w hwK).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left A B)) _)
  · obtain ⟨i, q, hq, hlen, rfl⟩ := hCover w hw hwK
    have hl : if i = 0 then q.1 ≤ -1 else 1 ≤ q.1 := by
      by_cases hi : i = 0 <;> simp [hi] at hlen ⊢ <;> exact hlen.le
    have habs : 1 ≤ |q.1| := by
      by_cases hi : i = 0
      · simp [hi] at hl
        linarith only [hl, neg_le_abs q.1]
      · simp [hi] at hl
        exact hl.trans (le_abs_self q.1)
    have hr : ENNReal.ofReal (Real.exp (-δ * (|q.1| - 1))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (sub_nonneg.2 habs)))
    refine (hB i hξ hM q.1 q.2 hl hq.2).trans ?_
    calc
      _ ≤ (B : ℝ≥0∞) * 1 * eLpNorm (weightedJet S d ξ) p S.measure :=
        mul_le_mul_left (mul_le_mul_right hr _) _
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right A B)) _

end JainFirst.NativeInterface
