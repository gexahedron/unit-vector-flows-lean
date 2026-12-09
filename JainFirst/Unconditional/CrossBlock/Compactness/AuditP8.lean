module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.SelectedCuts
public import JainFirst.Unconditional.CrossBlock.Compactness.ChainExtraction

/-!
# Axiom audit of package P8 (cuts and the retained chain, G2)

Package P8 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: the zero-Hamiltonian moving and exterior cuts
on confined selected profiles (`SelectedCuts.lean`) and the confined retained-chain extraction
(`ChainExtraction.lean`). The theorem `confinedChainExtraction_statement` checks that `confinedChainExtraction`
discharges the exported statement `ConfinedChainExtractionStatement` of `Interfaces.lean`. Every main declaration
depends only on the three standard axioms.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- `confinedChainExtraction` discharges the exported P8 statement `ConfinedChainExtractionStatement`. -/
theorem confinedChainExtraction_statement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    ConfinedChainExtractionStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro P hω _ he he' _ _ hj₀ hj₁ _ _ hL₀ hL₁ hC₀ hC₁ hH hFinite hT _ hK _ _ v _ hB hvK
  exact confinedChainExtraction P hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hFinite hT hK v hB hvK

end General

end JainFirst.Unconditional.CrossBlock.Confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_hamiltonianStrip_exterior_cuts_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_hamiltonianStrip_exterior_cuts_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.ConfinedSelectedStripProfile.tendsto_fixed_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.ConfinedSelectedStripProfile.tendsto_fixed_slice

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.ConfinedSelectedStripProfile.eventually_physical_body_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.ConfinedSelectedStripProfile.eventually_physical_body_close

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_selected_movingCuts_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_selected_movingCuts_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_retainedProfileChain_of_eventually_stationary_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_retainedProfileChain_of_eventually_stationary_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.selected_finite_endpoints_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.selected_finite_endpoints_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.confinedChainExtraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.confinedChainExtraction

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.confinedChainExtraction_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.confinedChainExtraction_statement
