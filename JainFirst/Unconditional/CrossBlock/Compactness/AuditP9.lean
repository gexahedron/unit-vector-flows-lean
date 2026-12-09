module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder
public import JainFirst.Unconditional.CrossBlock.Compactness.MassClosed

/-!
# Axiom audit of package P9 (cylinder instantiation and closing the mass reduction)

Package P9 of `research/agents/cross_block_bubbles/compactness/PLAN.md`. The theorems of `Cylinder.lean` discharge the
statements `FullAmbientInclusionIsometryStatement`, `CylinderLocalBubbleInstantiation` and
`CylinderChainExtractionInstantiation` of `Interfaces.lean` (the `…_statement` theorems below, checked by Lean).
`MassClosed.lean` gives the reductions of `Mass/Reduction.lean` and `Mass/Literal.lean` with both compactness
hypotheses `hBubble` and `hChain` discharged. Every main theorem depends only on the standard axioms.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace StripCompactness

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]

local instance confinedAuditP9ExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The exported P9 statement `FullAmbientInclusionIsometryStatement` holds. -/
theorem cobordismFixedBoundary_fullAmbientInclusion_isometry_statement :
    FullAmbientInclusionIsometryStatement D :=
  cobordismFixedBoundary_fullAmbientInclusion_isometry D

section Datum

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The exported P9 statement `CylinderLocalBubbleInstantiation` (local-bubble half) holds. -/
theorem cylindricalLocalBubble_of_datum_statement :
    CylinderLocalBubbleInstantiation D (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) := by
  intro j₀ j₁ _ _ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ K
  exact cylindricalLocalBubble_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ K

/-- The exported P9 statement `CylinderChainExtractionInstantiation` (chain half) holds. -/
theorem cylindricalChainExtraction_of_datum_statement :
    CylinderChainExtractionInstantiation D (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) := by
  intro j₀ j₁ _ _ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans K
  exact cylindricalChainExtraction_of_datum D j₀ j₁ hRange₀ hRange₁ A hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans K

end Datum

end JainFirst.Unconditional.CrossBlock.Confined

end

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cylindricalLocalBubble_of_datum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cylindricalLocalBubble_of_datum

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.isClosed_cobordismFixedBoundaryUpper_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.isClosed_cobordismFixedBoundaryUpper_literal

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cylindricalLocalBubble_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cylindricalLocalBubble_literal

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cylindricalLocalBubble_of_datum_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cylindricalLocalBubble_of_datum_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.pointwise_transverse_of_chord_transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.pointwise_transverse_of_chord_transverse

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cylindricalChainExtraction_of_datum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cylindricalChainExtraction_of_datum

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cylindricalChainExtraction_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cylindricalChainExtraction_literal

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_retained_chain_two_pi_of_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_retained_chain_two_pi_of_window

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.profileBubbleMass_of_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.profileBubbleMass_of_window

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_retained_chain_two_pi_literal_of_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_retained_chain_two_pi_literal_of_window

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.profileBubbleMass_literal_of_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.profileBubbleMass_literal_of_window

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.cylindricalChainExtraction_of_datum_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.cylindricalChainExtraction_of_datum_statement
