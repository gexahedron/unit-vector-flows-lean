module

public import JainFirst.Floer.GraphConstantDiscPhysicalGeometry
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all JainFirst.Floer.GraphConstantDiscSection
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts

/-!
# The original brane tangent in the retained adapted chart

Flattening the actual smooth embedding identifies its whole tangent
image.  Conjugating the chart differential by the retained linear
coordinates therefore recognizes exactly the original `TangentAt`
predicate, at every point of the charted brane support.
-/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

private theorem graphDiscBrane_tangentAt_iff_mem_tangent (B : BraneData I M)
    (hB : Injective B.embedding) (a : B.carrier) (v : TangentSpace I (B.embedding a)) :
    B.TangentAt (B.embedding a) v ↔ (show E from v) ∈ (B.tangent a : Submodule ℝ E) := by
  constructor
  · rintro ⟨b, hb, hv⟩
    have he : b = a := hB hb
    subst b
    change v ∈ (B.tangent a : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E) at hv
    simpa only [Submodule.map_id] using hv
  · intro hv
    refine ⟨a, rfl, ?_⟩
    change v ∈ (B.tangent a : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E)
    simpa only [Submodule.map_id] using hv

/-- The same physical chart frame reads the exact tangent predicate of
the original embedded brane, not an independently prescribed plane. -/
theorem graphDiscChartFrame_tangentAt
    (B : BraneData I M) [B.model.Boundaryless]
    (hB : IsSmoothEmbedding B.model I ∞ B.embedding)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F)
    (P : Submodule ℝ E)
    (hflat : ψ.toOpenPartialHomeomorph.IsImage B.support (P.map L.toLinearMap))
    {y : M} (hy : y ∈ ψ.source) (hys : y ∈ B.support) (v : TangentSpace I y) :
    graphDiscChartFrame ψ L y v ∈ P ↔ B.TangentAt y v := by
  obtain ⟨a, rfl⟩ := hys
  let b := V4.partialChartFrame ψ (B.embedding a) hy
  have hb : b v = mfderiv I 𝓘(ℝ, F) ψ (B.embedding a) v :=
    DFunLike.congr_fun (V4.partialChartFrame_toContinuousLinearMap ψ (B.embedding a) hy) v
  have hmem : b v ∈ P.map L.toLinearMap ↔ v ∈ B.tangent a := by
    rw [← V4.adaptedChart_frame_tangent hB hy hflat]
    constructor
    · rintro ⟨w, hw, hwv⟩
      exact b.injective hwv ▸ hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  rw [graphDiscBrane_tangentAt_iff_mem_tangent B hB.isEmbedding.injective a v,
    graphDiscChartFrame_apply ψ L hy]
  have hlinear : L.symm (mfderiv I 𝓘(ℝ, F) ψ (B.embedding a) v) ∈ P ↔
      mfderiv I 𝓘(ℝ, F) ψ (B.embedding a) v ∈ P.map L.toLinearMap := by
    constructor
    · intro hv
      exact ⟨L.symm (mfderiv I 𝓘(ℝ, F) ψ (B.embedding a) v), hv, L.apply_symm_apply _⟩
    · rintro ⟨w, hw, hwv⟩
      have h : L w = mfderiv I 𝓘(ℝ, F) ψ (B.embedding a) v := hwv
      rw [← h, L.symm_apply_apply]
      exact hw
  exact hlinear.trans (hb ▸ hmem)

end JainFirst.NativeInterface.V2
