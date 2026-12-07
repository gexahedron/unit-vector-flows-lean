module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPointwiseTrace
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
import all JainFirst.NativeInterface.V2.Data

/-! Read literal limiting trace ranges as the tangent of their original
embedded brane, at the physical endpoint itself. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {E H M B H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ B H'} [TopologicalSpace N] [ChartedSpace H' N]

theorem terminalRange_iff_originalEmbeddedTangent
    (j : SmoothEmbedding J I ∞ N M) (x : N) (y : M) (hx : j x = y)
    (F : E ≃L[ℝ] TangentSpace I y) (P : Submodule ℝ E)
    (hP : P = (mfderiv J I j x).range.comap F.toContinuousLinearMap.toLinearMap) :
    ∀ v, v ∈ P ↔ (cobordismFixedBoundary_embeddingBrane j).TangentAt y (F v) := by
  let b := cobordismFixedBoundary_embeddingBrane j
  intro v
  have h : b.TangentAt (j x) (show E from F v) ↔ (show E from F v) ∈ (mfderiv J I j x).range :=
    braneTangentAt_embedding_iff_mem_tangent b j.isSmoothEmbedding.isEmbedding.injective x _
  rw [hP]
  exact h.symm.trans ((congrArg (fun z : M ↦ b.TangentAt z (show E from F v)) hx).to_iff)

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
