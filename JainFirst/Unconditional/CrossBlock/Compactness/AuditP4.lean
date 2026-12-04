module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.LocalBubble

/-!
# Axiom audit of package P4 (Hofer bubbles and the local first bubble)

Package P4 of `research/agents/cross_block_bubbles/compactness/PLAN.md`. The exported theorems of P4 discharge the
statements `DensityBoundConfinedStatement`, `BlowupCentersConfinedStatement`, `LocalSphereConfinedStatement`,
`LocalDiscConfinedStatement` and `ConfinedLocalBubbleStatement` of `Interfaces.lean` (the `…_statement` theorems
below, checked by Lean). Every main theorem of `PlaneLimit`, `HalfPlaneLimit`, `DensityBound`, `LocalSphere`,
`LocalDisc` and `LocalBubble` depends only on the standard axioms.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option linter.unusedSectionVars false

section Statements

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

/-- The exported P4 statement `DensityBoundConfinedStatement` (input of P5b) holds. -/
theorem exists_nativeComplexDensity_le_gradient_sq_confined_statement (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    DensityBoundConfinedStatement (I := I) (form := form) W := by
  intro _ _ _ _ _ _ he he' hH _ hK
  exact exists_nativeComplexDensity_le_gradient_sq_confined he he' hH hK

/-- The exported P4 statement `BlowupCentersConfinedStatement` holds. -/
theorem exists_native_blowup_centers_of_concentrated_mass_confined_statement (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    BlowupCentersConfinedStatement (I := I) (form := form) W := by
  intro _ _ _ _ _ _ he he' hH _ hK u huK _ hδ _ hmass
  exact exists_native_blowup_centers_of_concentrated_mass_confined he he' hH hK u huK hδ hmass

/-- The exported P4 statement `LocalSphereConfinedStatement` holds. -/
theorem exists_sphere_of_native_infinite_boundary_distances_local_mass_confined_statement (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    LocalSphereConfinedStatement (I := I) (form := form) W := by
  intro _ _ _ _ _ hω _ he he' _ hK u hH huK _ _ _ _ hc hb ht hε hε₀ hR hscale _ hU hnear _ hA
  exact exists_sphere_of_native_infinite_boundary_distances_local_mass_confined hω he he' hK u hH huK
    hc hb ht hε hε₀ hR hscale hU hnear hA

/-- The exported P4 statement `LocalDiscConfinedStatement` holds. -/
theorem exists_disc_of_native_finite_boundary_distance_confined_statement (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    LocalDiscConfinedStatement (I := I) (I₀ := I₀) (N₀ := N₀) (form := form) W := by
  intro _ _ _ _ _ hω _ he he' _ hL hC upper hlabel _ hfixed _ hK u hH huK _ _ _ hc hε hε₀ hR _ hb
    hgap hscale _ hA
  exact exists_disc_of_native_finite_boundary_distance_confined hω he he' hL hC upper hlabel hfixed hK
    u hH huK hc hε hε₀ hR hb hgap hscale hA

/-- The exported P4 acceptance statement G1, `ConfinedLocalBubbleStatement`, holds. -/
theorem confinedLocalBubble_statement (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ConfinedLocalBubbleStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro P hω _ he he' _ _ hj₀ hj₁ _ _ hL₀ hL₁ hC₀ hC₁ hH _ hK
  exact confinedLocalBubble P hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hK

end Statements

end JainFirst.Unconditional.CrossBlock.Confined

end

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_C1_plane_limit_of_domain_derivative_bounds_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_C1_plane_limit_of_domain_derivative_bounds_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_C1_native_plane_of_infinite_boundary_distances_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_C1_native_plane_of_infinite_boundary_distances_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeComplexDensity_le_gradient_sq_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeComplexDensity_le_gradient_sq_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_native_blowup_centers_of_concentrated_mass_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_native_blowup_centers_of_concentrated_mass_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_sphere_of_native_infinite_boundary_distances_local_mass_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_sphere_of_native_infinite_boundary_distances_local_mass_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_disc_of_native_boundary_rescaling_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_disc_of_native_boundary_rescaling_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_disc_of_native_finite_boundary_distance_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_disc_of_native_finite_boundary_distance_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.confinedLocalBubble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.confinedLocalBubble

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeComplexDensity_le_gradient_sq_confined_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeComplexDensity_le_gradient_sq_confined_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_native_blowup_centers_of_concentrated_mass_confined_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_native_blowup_centers_of_concentrated_mass_confined_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_sphere_of_native_infinite_boundary_distances_local_mass_confined_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_sphere_of_native_infinite_boundary_distances_local_mass_confined_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_disc_of_native_finite_boundary_distance_confined_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_disc_of_native_finite_boundary_distance_confined_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.confinedLocalBubble_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.confinedLocalBubble_statement
