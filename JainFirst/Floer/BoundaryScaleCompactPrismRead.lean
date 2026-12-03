module

public import JainFirst.Floer.BoundaryScaleRectangleClassReads
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripPrismNativeCore

/-!
# The ordinary prism reader on the actual continuous complement

The existing native strip's rectangle readout depends only on the
compactified map and its literal side curves. This statement therefore
also reads the continuous filled complement at the same finite cut
positions, without making it a fictitious Hamiltonian solution.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Metric Set TauCeti
open scoped BigOperators

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

attribute [local instance] moduleConvexSpace

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {M : Type} [TopologicalSpace M] {L₀ L₁ : Set M}

/-- Extend an actual compact square by the two genuine clamped coordinates. -/
@[expose] def compactSquarePrism (f : C(Square,M)) : C(ℝ × ℝ,M) :=
  f.comp ⟨fun z ↦ (chordParameter z.1, chordParameter z.2), by fun_prop⟩

/-- The clamped side curves retain the actual original labels. -/
def compactSquarePrismSides (f : C(Square,M)) (hf₀ : ∀ s, f (s,0) ∈ L₀) (hf₁ : ∀ s, f (s,1) ∈ L₁) :
    ∀ j : Bool, C(ℝ, stripLabels L₀ L₁ j) :=
  Bool.rec
    ⟨fun s ↦ ⟨f (chordParameter s, 0), hf₀ _⟩,
      (f.continuous.comp (continuous_projIcc.prodMk continuous_const)).subtype_mk _⟩
    ⟨fun s ↦ ⟨f (chordParameter s, 1), hf₁ _⟩,
      (f.continuous.comp (continuous_projIcc.prodMk continuous_const)).subtype_mk _⟩

theorem compactSquarePrism_bottom (f : C(Square,M)) (hf₀ : ∀ s, f (s,0) ∈ L₀) (hf₁ : ∀ s, f (s,1) ∈ L₁)
    (s : ℝ) : compactSquarePrism f (s,0) = (compactSquarePrismSides f hf₀ hf₁ false s : M) := by
  simp [compactSquarePrism, compactSquarePrismSides, chordParameter]

theorem compactSquarePrism_top (f : C(Square,M)) (hf₀ : ∀ s, f (s,0) ∈ L₀) (hf₁ : ∀ s, f (s,1) ∈ L₁)
    (s : ℝ) : compactSquarePrism f (s,1) = (compactSquarePrismSides f hf₀ hf₁ true s : M) := by
  simp [compactSquarePrism, compactSquarePrismSides, chordParameter]

/-- The continuous square's signed integral class is precisely the full
geometric rectangle with its actual labels, not only when the map solves
a native equation. -/
theorem signedSquareClass_eq_compactPrismRectangle (f : C(Square,M))
    (hf₀ : ∀ s, f (s,0) ∈ L₀) (hf₁ : ∀ s, f (s,1) ∈ L₁) :
    signedSquareClass (stripLabels L₀ L₁) false true f hf₀ hf₁ =
      StripPrism.rectangleClass (stripLabels L₀ L₁) (compactSquarePrism f) (compactSquarePrismSides f hf₀ hf₁) 0 1 := by
  have hlow : StripPrism.affineSimplex (compactSquarePrism f) ![(0, 0), (1, 0), (1, 1)] =
      f.comp lowerTriangle := by
    ext z
    have haff : (StdSimplex.affineMapMk ![(0, 0), (1, 0), (1, 1)] z : ℝ × ℝ) =
        (1 - z.weights 0, z.weights 2) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(0, 0), (1, 0), (1, 1)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext <;> simp
      linarith [z.total_fin_three]
    change f (chordParameter
      ((StdSimplex.affineMapMk ![(0, 0), (1, 0), (1, 1)] z : ℝ × ℝ).1),
      chordParameter ((StdSimplex.affineMapMk ![(0, 0), (1, 0), (1, 1)] z : ℝ × ℝ).2)) =
        f (lowerTriangle z)
    rw [haff]
    change f (chordParameter ((reverseCoordinate 0 z : ChordInterval) : ℝ),
      chordParameter ((coordinate 2 z : ChordInterval) : ℝ)) =
        f (reverseCoordinate 0 z, coordinate 2 z)
    simp only [chordParameter, projIcc_val]
  have hupp : StripPrism.affineSimplex (compactSquarePrism f) ![(0, 0), (0, 1), (1, 1)] =
      f.comp upperTriangle := by
    ext z
    have haff : (StdSimplex.affineMapMk ![(0, 0), (0, 1), (1, 1)] z : ℝ × ℝ) =
        (z.weights 2, 1 - z.weights 0) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(0, 0), (0, 1), (1, 1)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext <;> simp
      linarith [z.total_fin_three]
    change f (chordParameter
      ((StdSimplex.affineMapMk ![(0, 0), (0, 1), (1, 1)] z : ℝ × ℝ).1),
      chordParameter ((StdSimplex.affineMapMk ![(0, 0), (0, 1), (1, 1)] z : ℝ × ℝ).2)) =
        f (upperTriangle z)
    rw [haff]
    change f (chordParameter ((coordinate 2 z : ChordInterval) : ℝ),
      chordParameter ((reverseCoordinate 0 z : ChordInterval) : ℝ)) =
        f (coordinate 2 z, reverseCoordinate 0 z)
    simp only [chordParameter, projIcc_val]
  have hb : StripPrism.affineSimplex ((compactSquarePrismSides f hf₀ hf₁ false)) ![0, 1] = (signedSquareSide (stripLabels L₀ L₁) false f 0 hf₀).comp orientedEdge := by
    ext z
    have haff : (StdSimplex.affineMapMk ![0, 1] z : ℝ) = z.weights 1 := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 2, z.weights i • ![(0 : ℝ), 1] i) = _
      rw [Fin.sum_univ_two]
      simp
    change f (chordParameter (StdSimplex.affineMapMk _ z), chordStart) =
      f (coordinate 1 z, chordStart)
    rw [haff]
    change f (chordParameter ((coordinate 1 z : ChordInterval) : ℝ), chordStart) = _
    simp only [chordParameter, projIcc_val]
  have ht : StripPrism.affineSimplex ((compactSquarePrismSides f hf₀ hf₁ true)) ![0, 1] = (signedSquareSide (stripLabels L₀ L₁) true f 1 hf₁).comp orientedEdge := by
    ext z
    have haff : (StdSimplex.affineMapMk ![0, 1] z : ℝ) = z.weights 1 := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 2, z.weights i • ![(0 : ℝ), 1] i) = _
      rw [Fin.sum_univ_two]
      simp
    change f (chordParameter (StdSimplex.affineMapMk _ z), chordFinish) =
      f (coordinate 1 z, chordFinish)
    rw [haff]
    change f (chordParameter ((coordinate 1 z : ChordInterval) : ℝ), chordFinish) = _
    simp only [chordParameter, projIcc_val]
  simp only [signedSquareClass, StripPrism.rectangleClass, StripPrism.rectangleChain, StripPrism.rectangleSides,
    StripPrism.affineChain, hlow, hupp, hb, ht]
  rfl

end JainFirst.Floer
