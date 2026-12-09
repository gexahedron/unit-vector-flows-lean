module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.LimitRealization
public import JainFirst.Unconditional.CrossBlock.Compactness.SliceWidth
public import JainFirst.Unconditional.CrossBlock.Compactness.PrincipalLevel
public import JainFirst.Unconditional.CrossBlock.Compactness.SelectedProfiles

/-!
# Axiom audit of package P6 (strip realization, principal level, selected profiles)

Package P6 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: the zero-Hamiltonian realization of a
filled confined limit as an actual strip (`LimitRealization.lean`), the confined slice width (`SliceWidth.lean`), the
confined principal level (`PrincipalLevel.lean`), and the confined persistent and selected profiles
(`SelectedProfiles.lean`), for zero-Hamiltonian strips with values in a compact region `K`. Each theorem depends only
on the three standard axioms.

The three `example`s at the end check that the theorems discharge the exported P6 statements
`StripOfFilledLimitStatement`, `PrincipalLevelConfinedStatement` and `SelectedProfilesConfinedStatement` of
`Interfaces.lean`.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_of_filled_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_of_filled_limit

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_limit_sliceWidth_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_limit_sliceWidth_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_principal_level_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_homogeneousStrip_principal_level_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.strip_complexDensity_eq_zero_of_stationary_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.strip_complexDensity_eq_zero_of_stationary_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_profile_of_positive_window_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_nativeStrip_profile_of_positive_window_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_confined_selected_profiles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_confined_selected_profiles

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

example : StripOfFilledLimitStatement (I := I) (form := form) := by
  intro P hω hH _ hK _ _ hC₀ hC₁ hdisc _ hv hCR hv₀ hv₁ harea hw hvK
  exact exists_homogeneousStrip_of_filled_limit P hω hH hK hC₀ hC₁ hdisc hv hCR hv₀ hv₁ harea hw hvK

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    PrincipalLevelConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro P hω _ he he' _ _ hj₀ hj₁ _ _ hL₀ hL₁ hC₀ hC₁ hH hDisc _ hK
  exact exists_homogeneousStrip_principal_level_confined P hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH
    hDisc hK

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    SelectedProfilesConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro P hω _ he he' _ _ hj₀ hj₁ _ _ hL₀ hL₁ hC₀ hC₁ hH hDisc _ hK _ hδ hGap
  exact exists_confined_selected_profiles P hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK hδ hGap

end General

end JainFirst.Unconditional.CrossBlock.Confined
