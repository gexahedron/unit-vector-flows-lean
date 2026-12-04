module

public import JainFirst.Unconditional.CrossBlock.Compactness.BubbleGaps
public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces

/-!
# Axiom audit of package P1 (area gaps for curves in a compact region)

Package P1 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: the confined plane gap along a converging
family, the confined half-plane gap, the confined frozen-sphere energy gap, the confined disc area gap and its
application to discs of the Floer interface. Each depends only on the three standard axioms.

The last section checks in Lean that the three exported P1 statements of `Interfaces.lean`
(`FrozenSphereGapConfinedStatement`, `DiscAreaGapConfinedStatement`, `DiscLeAreaOfGapConfinedStatement`) are
discharged verbatim by the compiled theorems, in the variable block (V) of PLAN §3.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_eventually_pos_plane_area_gap_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_eventually_pos_plane_area_gap_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_pos_halfPlane_area_gap_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_pos_halfPlane_area_gap_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_pos_frozen_sphere_energy_gap_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_pos_frozen_sphere_energy_gap_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_pos_disc_area_gap_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_pos_disc_area_gap_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.HolomorphicDisc.le_area_of_gap_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.HolomorphicDisc.le_area_of_gap_confined

/-! ### The exported P1 statements of `Interfaces.lean` are discharged by the P1 theorems -/

@[expose] public noncomputable section

open Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M]
  {F₀ H₀ N₀ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  {form : SmoothTwoForm I M}
  (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

example : FrozenSphereGapConfinedStatement (form := form) W := by
  intro D e hemb he K hK
  exact exists_pos_frozen_sphere_energy_gap_confined D hemb he hK

example : DiscAreaGapConfinedStatement (form := form) (I₀ := I₀) (N₀ := N₀) W := by
  intro J hJ hω i hL hC e hemb he K hK
  exact exists_pos_disc_area_gap_confined hJ hL hC hemb he hK

example : DiscLeAreaOfGapConfinedStatement (form := form) := by
  intro J L K ε hgap u huK hu
  exact HolomorphicDisc.le_area_of_gap_confined hgap u huK hu

end JainFirst.Unconditional.CrossBlock.Confined
