module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.Concentration
public import JainFirst.Unconditional.CrossBlock.Compactness.CompactMass

/-!
# Axiom audit of package P5b (concentration)

Package P5b of `research/agents/cross_block_bubbles/compactness/PLAN.md`: the confined concentration cost and the
concentration subsequence (`Concentration.lean`), compact-window mass convergence and the small-window collapse
(`CompactMass.lean`), for zero-Hamiltonian strips with values in a compact region `K`. Each theorem depends only on
the three standard axioms.

The four `example`s at the end check that the theorems discharge the exported P5b statements
`ConcentrationCostConfinedStatement`, `ConcentrationSubseqConfinedStatement`, `SmallWindowCollapseConfinedStatement`
and `CompactMassConfinedStatement` of `Interfaces.lean`.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_native_concentration_cost_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_native_concentration_cost_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_concentration_subseq_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_concentration_subseq_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.tendsto_nativeCompactMass_of_homogeneous_jets_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.tendsto_nativeCompactMass_of_homogeneous_jets_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_smallWindow_collapse_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_smallWindow_collapse_confined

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
    ConcentrationCostConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro _ _ _ hω _ he he' _ _ hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH _ hK
  exact exists_native_concentration_cost_confined hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hK

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ConcentrationSubseqConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro _ _ _ hω _ he he' _ _ hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH _ hK
  exact exists_homogeneousStrip_concentration_subseq_confined hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hK

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    SmallWindowCollapseConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro _ _ _ _ _ _ he he' hω _ _ hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ _ hK u hH huK _ _ hA hR hmass
  exact exists_nativeStrip_smallWindow_collapse_confined he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hK u hH
    huK hA hR hmass

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    CompactMassConfinedStatement (I := I) (form := form) W := by
  intro _ _ _ _ _ _ he he' _ hK u hH huK Z _ hv hval hjets _ hK' hKS hgrad
  exact tendsto_nativeCompactMass_of_homogeneous_jets_confined he he' hK u hH huK Z hv hval hjets
    hK' hKS hgrad

end General

end JainFirst.Unconditional.CrossBlock.Confined
