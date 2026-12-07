module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts

/-!
# The exact original curved trace in its flattening chart

The common Darboux plane is the entire derivative image of the true
embedded brane, not a rank-matched substitute. The existing adapted-chart
tangent theorem uses the same embedded manifold: its local smooth
retraction lifts a line in the exact flat plane. The chain rule recovers
the literal chart differential composed with the embedding differential
on the noncompact cylindrical target.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E V F H H' M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [MetricSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- The derivative of the literal curved embedding, in any exact
flattening chart, has range the whole flat plane. No finrank or abstract
model-plane hypothesis is assumed separately. -/
theorem chart_embedding_derivative_range_eq_plane
    (j : SmoothEmbedding I' I ∞ N M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (B : Submodule ℝ V)
    (hFlat : ψ.toOpenPartialHomeomorph.IsImage (range j) B)
    (p : N) (hp : j p ∈ ψ.source) :
    ((mfderiv I 𝓘(ℝ,V) ψ (j p)).comp (mfderiv I' I j p)).range = B := by
  have hj : MDifferentiableAt I' I j p := j.contMDiff.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt I 𝓘(ℝ,V) ψ (j p) := ψ.mdifferentiableAt (by simp) hp
  have hRange := adaptedChart_mfderiv_range (i := (j : N → M)) j.isSmoothEmbedding hp hFlat
  rw [mfderiv_comp p hψ hj] at hRange
  exact hRange

/-- Pulling the stationary Darboux plane back by the actual centre frame
recovers the exact original curved-brane tangent plane. -/
theorem chart_frame_mem_plane_iff_original_trace
    (j : SmoothEmbedding I' I ∞ N M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (B : Submodule ℝ V)
    (hFlat : ψ.toOpenPartialHomeomorph.IsImage (range j) B)
    (p : N) (hp : j p ∈ ψ.source) (v : TangentSpace I (j p)) :
    partialChartFrame ψ (j p) hp v ∈ B ↔ v ∈ (mfderiv I' I j p).range := by
  rw [← chart_embedding_derivative_range_eq_plane j ψ B hFlat p hp]
  constructor
  · intro hv
    obtain ⟨w,hw⟩ := hv
    have hf := (partialChartFrame ψ (j p) hp).injective
    refine ⟨w,hf ?_⟩
    rw [← partialChartFrame_toContinuousLinearMap ψ (j p) hp] at hw
    exact hw
  · rintro ⟨w,rfl⟩
    refine ⟨w,?_⟩
    rw [← partialChartFrame_toContinuousLinearMap ψ (j p) hp]
    rfl

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.chart_embedding_derivative_range_eq_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.chart_embedding_derivative_range_eq_plane

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.chart_frame_mem_plane_iff_original_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.chart_frame_mem_plane_iff_original_trace
