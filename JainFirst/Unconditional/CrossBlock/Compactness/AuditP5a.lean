module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.EdgeJets
public import JainFirst.Unconditional.CrossBlock.Compactness.StripFillings

/-!
# Axiom audit of package P5a (strip-limit regularity)

Package P5a of `research/agents/cross_block_bubbles/compactness/PLAN.md`: edge regularity of strip limits for
closed labels (`EdgeJets.lean`) and the fillings of strip limits with values in a compact region
(`StripFillings.lean`). Each theorem depends only on the three standard axioms.

The two `example`s at the end check that the theorems discharge the exported P5a statements
`ClosedSmoothClosedLabelsStatement` and `FilledLimitConfinedStatement` of `Interfaces.lean`.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.higher_convergence_at_halfPlane_edge_closedLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.higher_convergence_at_halfPlane_edge_closedLabels

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.higher_convergence_native_closed_edge_closedLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.higher_convergence_native_closed_edge_closedLabels

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.higher_convergence_homogeneous_closed_edge_closedLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  JainFirst.Unconditional.CrossBlock.Confined.higher_convergence_homogeneous_closed_edge_closedLabels

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.homogeneousStrip_limit_closed_smooth_closedLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.homogeneousStrip_limit_closed_smooth_closedLabels

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStripTime_interior_filling_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStripTime_interior_filling_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStripTime_boundary_filling_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStripTime_boundary_filling_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_closedEdge_filling_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_closedEdge_filling_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_filled_limit_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_filled_limit_confined

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M}

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ClosedSmoothClosedLabelsStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) (form := form) W := by
  intro _ _ _ _ _ _ he he' hω _ _ hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ u hH Z _ hv hval hgrad
  exact homogeneousStrip_limit_closed_smooth_closedLabels he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ u hH Z
    hv hval hgrad

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    FilledLimitConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) (form := form) W := by
  intro _ _ _ _ he hω _ _ hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ _ hK Z hZS _ hv hCR htrace₀ htrace₁ harea hvK
  exact exists_homogeneousStrip_filled_limit_confined he hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hK Z hZS hv hCR
    htrace₀ htrace₁ harea hvK

end General

end JainFirst.Unconditional.CrossBlock.Confined
