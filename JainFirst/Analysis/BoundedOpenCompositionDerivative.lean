module

public import JainFirst.Analysis.BoundedOpenComposition
public import JainFirst.Analysis.CompactRangeSuperposition

/-! The exact Banach derivative of the existing open-domain superposition. -/

public noncomputable section

open Filter Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Analysis

variable {α V Y : Type} [TopologicalSpace α]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ V] [NormedSpace ℝ Y] in
/-- Both actual coefficient readers agree on the original admissible domain. -/
theorem boundedOpenComposition_eq_boundedRangeComposition
    (G : V → Y) (U : Set V) (hG : ContinuousOn G U)
    (f : α →ᵇ V) (hf : f ∈ boundedCompositionDomain U) :
    boundedOpenComposition G U hG f = boundedRangeComposition G U hG f := by
  obtain ⟨C, hC⟩ := f.isBounded_range.isCompact_closure.exists_bound_of_continuousOn
    (hG.mono hf)
  apply BoundedContinuousFunction.ext
  intro z
  rw [boundedOpenComposition_apply G U hG hf,
    boundedRangeComposition_apply G U hG f
      (fun w ↦ hf (subset_closure (mem_range_self w)))
      ⟨C, fun w ↦ hC (f w) (subset_closure (mem_range_self w))⟩]

/-- At every admissible state, the derivative is multiplication by the
actual pointwise coefficient derivative, on the same bounded-value space. -/
theorem hasFDerivAt_boundedOpenComposition
    {G : V → Y} {U : Set V} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (f : α →ᵇ V) (hf : f ∈ boundedCompositionDomain U) :
    ∃ Φ : α →ᵇ (V →L[ℝ] Y), (∀ z, Φ z = fderiv ℝ G (f z)) ∧
      HasFDerivAt (boundedOpenComposition G U hG.continuousOn)
        (BoundedContinuousFunction.applyCLM Φ) f := by
  obtain ⟨Φ, hΦ, hD⟩ := hasFDerivAt_boundedRangeComposition_of_isCompact hU hG f
    f.isBounded_range.isCompact_closure hf subset_closure
  refine ⟨Φ, hΦ, hD.congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_boundedCompositionDomain hU).mem_nhds hf] with g hg
  exact boundedOpenComposition_eq_boundedRangeComposition G U hG.continuousOn g hg

end JainFirst.Analysis
