module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneDisc

/-!
# Axiom audit of package P3 (confined boundary removal and Lagrangian disc filling)

The two exported theorems of package P3 discharge the statements `BoundaryFillingConfinedStatement` and
`HolomorphicDiscOfHalfPlaneConfinedStatement` of `Interfaces.lean` (checked below by Lean). Every main theorem of
`BoundaryPuncture`, `BoundaryRemoval` and `HalfPlaneDisc` depends only on the standard axioms.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

section Statements

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

/-- The exported P3 statement `BoundaryFillingConfinedStatement` holds. -/
theorem exists_smooth_lagrangian_boundary_filling_of_isClosed_confined_statement (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    BoundaryFillingConfinedStatement (I := I) (I' := I') (N := N) (form := form) W := by
  intro _ _ e he K hK J u x₀ R hω hclosed hJ i hL hC hx₀ hR hu hCR huL henergy huK
  exact exists_smooth_lagrangian_boundary_filling_of_isClosed_confined he hK hC hω hclosed hJ hL
    hx₀ hR hu hCR huL henergy huK

/-- The exported P3 statement `HolomorphicDiscOfHalfPlaneConfinedStatement` holds. -/
theorem exists_holomorphicDisc_of_finite_area_halfPlane_confined_statement (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    HolomorphicDiscOfHalfPlaneConfinedStatement (I := I) (I' := I') (N := N) (form := form) W := by
  intro _ e he K hK J j hω hclosed hJ hL hC u hu hcr hub harea huK
  exact exists_holomorphicDisc_of_finite_area_halfPlane_confined he hK hC hω hclosed hJ hL hu hcr hub
    harea huK

end Statements

end JainFirst.Unconditional.CrossBlock.Confined

end

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_lagrangian_boundary_filling_of_isClosed_confined_statement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_lagrangian_boundary_filling_of_isClosed_confined_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined_statement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined_statement

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_boundaryAmbient_deriv_sq_le_areaDensity_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_boundaryAmbient_deriv_sq_le_areaDensity_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_boundaryPuncture_ambient_gradient_bound_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_boundaryPuncture_ambient_gradient_bound_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.eventually_boundaryPuncture_mem_lagrangianNeighborhood_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.eventually_boundaryPuncture_mem_lagrangianNeighborhood_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_continuousOn_update_lagrangian_boundary_of_areaEuler_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_continuousOn_update_lagrangian_boundary_of_areaEuler_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_continuousOn_update_lagrangian_boundary_of_isClosed_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_continuousOn_update_lagrangian_boundary_of_isClosed_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_lagrangian_boundary_filling_of_isClosed_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_lagrangian_boundary_filling_of_isClosed_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_halfPlane_filling_at_infinity_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_smooth_halfPlane_filling_at_infinity_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined
