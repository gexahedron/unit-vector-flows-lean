module

public import JainFirst.Pairwise.ContinuationChartCaps

/-!
# Centred boundary geometry of a prescribed retained chart

The endpoint-rate witnesses choose their charts once, before the continuation
parameter, solution, relative family or neck.  The strengthened handoffs below
keep the centre, target ball and both linear boundary images of those very
charts together with the existing radial and full-product cap constructions.
No independently selected chart is identified with a prior choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4200000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Centred linear-boundary geometry of a prescribed chart.  The chart is a
parameter, so this record cannot replace it by a second existential choice. -/
structure CenteredBoundaryGeometry
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (x : M) (L₀ L₁ : Set M) where
  lowerPlane : Submodule ℝ V
  upperPlane : Submodule ℝ V
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset_target : ball (0 : V) radius ⊆ ψ.target
  center_mem : x ∈ ψ.source
  center_eq_zero : ψ x = 0
  lower_image : ψ.toOpenPartialHomeomorph.IsImage L₀ lowerPlane
  upper_image : ψ.toOpenPartialHomeomorph.IsImage L₁ upperPlane

/-- Read the two boundary labels through literal equalities.  Every chart,
plane, centre and radius field remains the original field. -/
def CenteredBoundaryGeometry.relabel
    {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {x : M}
    {L₀ L₁ K₀ K₁ : Set M} (G : CenteredBoundaryGeometry ψ x L₀ L₁)
    (h₀ : L₀ = K₀) (h₁ : L₁ = K₁) : CenteredBoundaryGeometry ψ x K₀ K₁ where
  lowerPlane := G.lowerPlane
  upperPlane := G.upperPlane
  radius := G.radius
  radius_pos := G.radius_pos
  ball_subset_target := G.ball_subset_target
  center_mem := G.center_mem
  center_eq_zero := G.center_eq_zero
  lower_image := by
    rw [← h₀]
    exact G.lower_image
  upper_image := by
    rw [← h₁]
    exact G.upper_image

end JainFirst.Unconditional.ContinuationCollaredClass
