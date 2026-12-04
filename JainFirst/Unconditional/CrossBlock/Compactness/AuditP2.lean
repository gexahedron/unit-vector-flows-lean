module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.SphereRemoval

/-!
# Axiom audit of package P2 (interior removal of singularities)

Package P2 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: the confined limit at a finite-area
interior puncture, the confined smooth removal of the puncture, the confined removal at infinity, the confined
extension of a finite-area plane to the Riemann sphere and its packaging as a sphere of the Floer interface with
values in the compact region. Each depends only on the three standard axioms.

The two `example`s at the end check that the theorems discharge the exported P2 statements
`HolomorphicSphereOfPlaneConfinedStatement` and `ContMDiffOnUpdateConfinedStatement` of `Interfaces.lean`.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_tendsto_nhdsNE_of_finite_area_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_tendsto_nhdsNE_of_finite_area_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_contMDiffOn_update_of_finite_area_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_contMDiffOn_update_of_finite_area_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_contMDiffOn_update_comp_inv_of_finite_area_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  JainFirst.Unconditional.CrossBlock.Confined.exists_contMDiffOn_update_comp_inv_of_finite_area_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_contMDiff_onePoint_elim_of_finite_area_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_contMDiff_onePoint_elim_of_finite_area_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_holomorphicSphere_of_finite_area_plane_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_holomorphicSphere_of_finite_area_plane_confined

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] {form : SmoothTwoForm I M}

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    HolomorphicSphereOfPlaneConfinedStatement (I := I) (form := form) W := by
  intro _ hemb he _ hK hω _ hJ _ hu hcr harea huK
  exact exists_holomorphicSphere_of_finite_area_plane_confined hemb he hK hω hJ hu hcr harea huK

end General

section Removal

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ContMDiffOnUpdateConfinedStatement (I := I) (form := form) W := by
  intro _ hemb he _ hK hω _ hJ _ _ _ hR hu hCR harea huK
  exact exists_contMDiffOn_update_of_finite_area_confined hemb he hK hω hJ hR hu hCR harea huK

end Removal

end JainFirst.Unconditional.CrossBlock.Confined
