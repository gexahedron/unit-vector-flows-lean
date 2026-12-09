module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.Native.BlockCSpheres
public import JainFirst.HolomorphicDiscEnergyGap
import all JainFirst.Floer.Disc

/-!
# A uniform positive cost for actual block bubbles

The two native boundary presentations have different source models. The existing
disc energy-gap theorem applies to each separately; their minimum gives one
positive cost. Together with the actual sphere threshold this bounds every
nonconstant bubble without assuming extraction or a component index balance.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

private theorem disc_not_constant {L : Set (Fin 3 → UnitSphere)}
    (u : Disc (sphereProductModel (Fin 3)) L) (hu : u.Nonconstant) :
    ¬∃ p, EqOn u (fun _ ↦ p) (Metric.closedBall 0 1) := by
  rintro ⟨p, hp⟩
  obtain ⟨z, w, hzw⟩ := hu
  exact hzw ((hp z.property).trans (hp w.property).symm)

/-- Nonconstant discs on either literal block label have one positive area cost. -/
theorem exists_pos_block_disc_area_gap (t : ℝ) :
    ∃ ε > 0,
      (∀ u : HolomorphicDisc (sphereProductModel (Fin 3)) (TiltedTorus.vertexTorus t)
        (potentialProductStructure (Fin 3)), u.val.Nonconstant →
          ε ≤ u.val.area (sphereProductForm (Fin 3))) ∧
      (∀ u : HolomorphicDisc (sphereProductModel (Fin 3)) trine
        (potentialProductStructure (Fin 3)), u.val.Nonconstant →
          ε ≤ u.val.area (sphereProductForm (Fin 3))) := by
  obtain ⟨ε₀, hε₀, h₀⟩ := exists_pos_disc_area_gap
    (productStructure_compatible (Fin 3)).tames (lowerParam_lagrangian t)
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_disc_area_gap
    (productStructure_compatible (Fin 3)).tames upperParam_lagrangian
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_, ?_⟩
  · intro u hu
    apply (min_le_left _ _).trans
    apply h₀ (u.val.smooth.of_le (by simp)) u.property
    · simpa only [range_lowerParam] using u.val.boundary
    · exact disc_not_constant u.val hu
  · intro u hu
    apply (min_le_right _ _).trans
    apply h₁ (u.val.smooth.of_le (by simp)) u.property
    · simpa only [range_upperParam] using u.val.boundary
    · exact disc_not_constant u.val hu

/-- One positive area threshold applies to every actual nonconstant block component. -/
theorem exists_pos_block_component_area_gap (t : ℝ) :
    ∃ δ > 0,
      (∀ u : HolomorphicSphere (potentialProductStructure (Fin 3)),
        (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area (sphereProductForm (Fin 3))) ∧
      (∀ u : HolomorphicDisc (sphereProductModel (Fin 3)) (TiltedTorus.vertexTorus t)
        (potentialProductStructure (Fin 3)), u.val.Nonconstant →
          δ ≤ u.val.area (sphereProductForm (Fin 3))) ∧
      (∀ u : HolomorphicDisc (sphereProductModel (Fin 3)) trine
        (potentialProductStructure (Fin 3)), u.val.Nonconstant →
          δ ≤ u.val.area (sphereProductForm (Fin 3))) := by
  obtain ⟨ε, hε, h₀, h₁⟩ := exists_pos_block_disc_area_gap t
  refine ⟨min (4 * Real.pi) ε, lt_min (by positivity) hε, ?_, ?_, ?_⟩
  · intro u hu
    exact (min_le_left _ _).trans (block_sphere_four_pi_le_area u hu)
  · intro u hu
    exact (min_le_right _ _).trans (h₀ u hu)
  · intro u hu
    exact (min_le_right _ _).trans (h₁ u hu)

end JainFirst.Native.Slice.Block
