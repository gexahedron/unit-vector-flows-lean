module

public import JainFirst.Floer.GraphConstantDiscMarkedSection
public import JainFirst.Floer.GraphConstantDiscSection
public import JainFirst.Floer.GraphConstantDiscTube

/-!
# Retained smooth coordinates of one physical constant-disc section

This record retains the adapted chart used to construct the actual
section. Its formulas concern the same map and frame as the retained
nonlinear residual and full linearization. They therefore support later
intrinsic-evaluation and physical-variation proofs without choosing a
second section or replacing the original brane.
-/

public noncomputable section

open Complex Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E C F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual adapted chart, value formula, and frame of one selected
constant section, retained on its entire neighbourhood and closed disc. -/
structure GraphConstantDiscIntrinsicCoordinates
    (e : E ≃L[ℝ] C) (hq : 2 < q) {P : Submodule ℝ E}
    {J : SmoothAlmostComplexStructure I M} {y : M} {S : Set M} {k : ℤ}
    (d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J y S k) where
  chart : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞
  centre_source : y ∈ chart.source
  linear : E ≃L[ℝ] (F × F)
  horizontal : ∀ v, (linear v).2 = 0 ↔ v ∈ P
  flat : chart.toOpenPartialHomeomorph.IsImage S {v | v.2 = 0}
  values : ∀ x ∈ d.U, ∀ z : closedBall (0 : ℂ) 1,
    chart y + linear (graphConstantDiscValue e P hq x z) ∈ chart.target
  map_eq : ∀ x ∈ d.U, ∀ z : closedBall (0 : ℂ) 1,
    d.map x z = chart.symm (chart y + linear (graphConstantDiscValue e P hq x z))
  frame_eq : ∀ x z, d.frame x z = graphDiscChartFrame chart linear (d.map x z)

end JainFirst.NativeInterface.V2
