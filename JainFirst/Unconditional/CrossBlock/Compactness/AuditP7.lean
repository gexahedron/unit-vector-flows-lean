module

public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.Necks
public import JainFirst.Unconditional.CrossBlock.Compactness.NeckMatching
public import JainFirst.Unconditional.CrossBlock.Compactness.AnalyticGap

/-!
# Axiom audit of package P7 (necks and the confined analytic gap)

Package P7 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: confined neck slice and gradient controls
(`Necks.lean`), matching of chords across necks (`NeckMatching.lean`), and the confined analytic energy gap for
nonstationary zero-Hamiltonian strips with values in a compact region `K` (`AnalyticGap.lean`). Each theorem depends
only on the three standard axioms.

The three `example`s at the end check that the theorems discharge the exported P7 statements
`NeckChordsMatchConfinedStatement`, `StationaryOfWindowsSmallConfinedStatement` and `ConfinedAnalyticGapStatement`
of `Interfaces.lean`.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_movingNeck_sliceWidth_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_movingNeck_sliceWidth_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_movingNeck_gradientBound_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_movingNeck_gradientBound_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_locallySmallNeck_controls_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.nativeStrip_locallySmallNeck_controls_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.chord_eq_of_start_eq_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.chord_eq_of_start_eq_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.confined_neck_chords_match_of_local_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.confined_neck_chords_match_of_local_mass

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.stripDensity_eq_area_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.stripDensity_eq_area_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.abs_strip_neck_mass_le_cut_product_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.abs_strip_neck_mass_le_cut_product_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.strip_energy_eq_zero_of_bounded_cut_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.strip_energy_eq_zero_of_bounded_cut_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.isDiscrete_inter_of_transverse_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.isDiscrete_inter_of_transverse_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.eventually_stationary_of_all_windows_small_confined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.eventually_stationary_of_all_windows_small_confined

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_confined_analytic_energyGap_at_chords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_confined_analytic_energyGap_at_chords

/--
info: 'JainFirst.Unconditional.CrossBlock.Confined.exists_confined_analytic_energyGap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.Confined.exists_confined_analytic_energyGap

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
    NeckChordsMatchConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro P _ he he' hω _ _ hj₀ hj₁ _ _ hL₀ hL₁ hC₀ hC₁ hH hDisc _ hK _ _ g h u _ hA huK a b hab hMass
    hstart hfinish
  exact confined_neck_chords_match_of_local_mass P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK g h u
    hA huK a b hab hMass hstart hfinish

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    StationaryOfWindowsSmallConfinedStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro P _ he he' hω _ _ hj₀ hj₁ _ _ hL₀ hL₁ hC₀ hC₁ hH hT _ hK _ _ u _ hA huK hMass
  exact eventually_stationary_of_all_windows_small_confined P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hT
    hK u hA huK hMass

example (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ConfinedAnalyticGapStatement (I := I) (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
      (form := form) W := by
  intro P hω _ he he' _ _ hj₀ hj₁ _ _ hL₀ hL₁ hC₀ hC₁ hH hT _ hK
  exact exists_confined_analytic_energyGap P hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hT hK

end General

end JainFirst.Unconditional.CrossBlock.Confined
