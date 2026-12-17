module

public import JainFirst.StripPrismSubdivisionCore
public import JainFirst.Floer.StripClassCore
import all JainFirst.StripPrismSubdivisionCore
import all JainFirst.Floer.StripClassCore
import Mathlib.Tactic.Linarith

/-!
# Native strip representatives and finite decompositions

The rectangle convention agrees with the native compactified strip class.
Consequently the explicit vertical-cut prisms apply to actual strips, with their
Hamiltonian chord edges and the original two boundary labels.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open scoped Simplicial ContDiff Manifold

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ

@[instance_reducible] private def moduleConvexSpace
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ConvexSpace ℝ V := .ofModule

attribute [local instance] moduleConvexSpace

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Extend the compactified strip to the plane by clamping both coordinates. -/
def Strip.prismMap (u : Strip D input output) : C(ℝ × ℝ, M) :=
  u.map.comp ⟨fun z ↦ (chordParameter z.1, chordParameter z.2), by fun_prop⟩

/-- The clamped horizontal curves, as curves in the original boundary labels. -/
def Strip.prismSides (u : Strip D input output) : ∀ j : Bool, C(ℝ, stripLabels L₀ L₁ j) :=
  Bool.rec
    ⟨fun s ↦ ⟨u.map (chordParameter s, chordStart), u.atLower _⟩,
      (u.map.continuous.comp (continuous_projIcc.prodMk continuous_const)).subtype_mk _⟩
    ⟨fun s ↦ ⟨u.map (chordParameter s, chordFinish), u.atUpper _⟩,
      (u.map.continuous.comp (continuous_projIcc.prodMk continuous_const)).subtype_mk _⟩

/-- The lower rectangle side is the native lower labelled curve. -/
theorem Strip.prismMap_bottom (u : Strip D input output) (s : ℝ) :
    u.prismMap (s, 0) = (u.prismSides false s : M) := by
  simp [Strip.prismMap, Strip.prismSides, chordParameter]

/-- The upper rectangle side is the native upper labelled curve. -/
theorem Strip.prismMap_top (u : Strip D input output) (s : ℝ) :
    u.prismMap (s, 1) = (u.prismSides true s : M) := by
  simp [Strip.prismMap, Strip.prismSides, chordParameter]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric rectangle representative is exactly the native strip class. -/
theorem Strip.polygonClass_eq_rectangleClass (u : Strip D input output) :
    u.polygonClass = StripPrism.rectangleClass (stripLabels L₀ L₁)
      u.prismMap u.prismSides 0 1 := by
  have hlow : StripPrism.affineSimplex u.prismMap ![(0, 0), (1, 0), (1, 1)] =
      u.map.comp lowerTriangle := by
    ext z
    have haff : (StdSimplex.affineMapMk ![(0, 0), (1, 0), (1, 1)] z : ℝ × ℝ) =
        (1 - z.weights 0, z.weights 2) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(0, 0), (1, 0), (1, 1)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext <;> simp
      linarith [z.total_fin_three]
    change u.map (chordParameter
      ((StdSimplex.affineMapMk ![(0, 0), (1, 0), (1, 1)] z : ℝ × ℝ).1),
      chordParameter ((StdSimplex.affineMapMk ![(0, 0), (1, 0), (1, 1)] z : ℝ × ℝ).2)) =
        u.map (lowerTriangle z)
    rw [haff]
    change u.map (chordParameter ((reverseCoordinate 0 z : ChordInterval) : ℝ),
      chordParameter ((coordinate 2 z : ChordInterval) : ℝ)) =
        u.map (reverseCoordinate 0 z, coordinate 2 z)
    simp only [chordParameter, projIcc_val]
  have hupp : StripPrism.affineSimplex u.prismMap ![(0, 0), (0, 1), (1, 1)] =
      u.map.comp upperTriangle := by
    ext z
    have haff : (StdSimplex.affineMapMk ![(0, 0), (0, 1), (1, 1)] z : ℝ × ℝ) =
        (z.weights 2, 1 - z.weights 0) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(0, 0), (0, 1), (1, 1)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext <;> simp
      linarith [z.total_fin_three]
    change u.map (chordParameter
      ((StdSimplex.affineMapMk ![(0, 0), (0, 1), (1, 1)] z : ℝ × ℝ).1),
      chordParameter ((StdSimplex.affineMapMk ![(0, 0), (0, 1), (1, 1)] z : ℝ × ℝ).2)) =
        u.map (upperTriangle z)
    rw [haff]
    change u.map (chordParameter ((coordinate 2 z : ChordInterval) : ℝ),
      chordParameter ((reverseCoordinate 0 z : ChordInterval) : ℝ)) =
        u.map (coordinate 2 z, reverseCoordinate 0 z)
    simp only [chordParameter, projIcc_val]
  have hb : StripPrism.affineSimplex (u.prismSides false) ![0, 1] = lowerSide u := by
    ext z
    have haff : (StdSimplex.affineMapMk ![0, 1] z : ℝ) = z.weights 1 := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 2, z.weights i • ![(0 : ℝ), 1] i) = _
      rw [Fin.sum_univ_two]
      simp
    change u.map (chordParameter (StdSimplex.affineMapMk _ z), chordStart) =
      u.map (coordinate 1 z, chordStart)
    rw [haff]
    change u.map (chordParameter ((coordinate 1 z : ChordInterval) : ℝ), chordStart) = _
    simp only [chordParameter, projIcc_val]
  have ht : StripPrism.affineSimplex (u.prismSides true) ![0, 1] = upperSide u := by
    ext z
    have haff : (StdSimplex.affineMapMk ![0, 1] z : ℝ) = z.weights 1 := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 2, z.weights i • ![(0 : ℝ), 1] i) = _
      rw [Fin.sum_univ_two]
      simp
    change u.map (chordParameter (StdSimplex.affineMapMk _ z), chordFinish) =
      u.map (coordinate 1 z, chordFinish)
    rw [haff]
    change u.map (chordParameter ((coordinate 1 z : ChordInterval) : ℝ), chordFinish) = _
    simp only [chordParameter, projIcc_val]
  simp only [StripPrism.rectangleClass, StripPrism.rectangleChain, StripPrism.rectangleSides,
    StripPrism.affineChain, hlow, hupp, hb, ht]
  rfl

/-- Every vertical cut of the native compactification gives the exact sum of its two classes. -/
theorem Strip.polygonClass_eq_cut (u : Strip D input output) (b : ℝ) :
    u.polygonClass =
      StripPrism.rectangleClass (stripLabels L₀ L₁) u.prismMap u.prismSides 0 b +
        StripPrism.rectangleClass (stripLabels L₀ L₁) u.prismMap u.prismSides b 1 := by
  rw [u.polygonClass_eq_rectangleClass]
  exact StripPrism.rectangleClass_cut _ _ _ u.prismMap_bottom u.prismMap_top 0 b 1

end JainFirst.Floer

namespace JainFirst.StripPrism

open HomologicalComplex.homotopyCofiber

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {M : Type} [TopologicalSpace M] (L : Bool → Set M)

/-- The degree-two cone representative of a geometric rectangle. -/
def rectangleRepresentative (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j)) (a b : ℝ) :
    (polygonComplex (TopCat.of M) L).X 2 :=
  inrX (labelledInclusion (TopCat.of M) L) 2 (rectangleChain f a b) -
    inlX (labelledInclusion (TopCat.of M) L) 1 2 rfl (rectangleSides L g a b)

/-- A finite sum of the geometric cut prisms for an arbitrary list of cuts. -/
def partitionPrism (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j)) (x : ℕ → ℝ) (n : ℕ) :
    (polygonComplex (TopCat.of M) L).X 3 :=
  ∑ i ∈ Finset.range n, cutPrism L f g (x 0) (x (i + 1)) (x (i + 2))

/-- The explicit finite prism compares a whole window with all consecutive subwindows. -/
theorem partitionPrism_boundary (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j))
    (hbot : ∀ s, f (s, 0) = (g false s : M))
    (htop : ∀ s, f (s, 1) = (g true s : M)) (x : ℕ → ℝ) (n : ℕ) :
    (polygonComplex (TopCat.of M) L).d 3 2 (partitionPrism L f g x n) =
      rectangleRepresentative L f g (x 0) (x (n + 1)) -
        ∑ i ∈ Finset.range (n + 1), rectangleRepresentative L f g (x i) (x (i + 1)) := by
  induction n with
  | zero => simp [partitionPrism]
  | succ n ih =>
    have hc := cutPrism_boundary L f g hbot htop (x 0) (x (n + 1)) (x (n + 2))
    change (polygonComplex (TopCat.of M) L).d 3 2
      ((∑ i ∈ Finset.range (n + 1), cutPrism L f g (x 0) (x (i + 1)) (x (i + 2)))) = _
    rw [Finset.sum_range_succ, map_add]
    change (polygonComplex (TopCat.of M) L).d 3 2 (partitionPrism L f g x n) + _ = _
    rw [ih, hc]
    conv_rhs => rw [Finset.sum_range_succ]
    change rectangleRepresentative L f g (x 0) (x (n + 1)) - _ +
      (rectangleRepresentative L f g (x 0) (x (n + 2)) -
        (rectangleRepresentative L f g (x 0) (x (n + 1)) +
          rectangleRepresentative L f g (x (n + 1)) (x (n + 2)))) = _
    abel

/-- Classes of consecutive geometric windows add, with no assumptions on the cut order. -/
theorem rectangleClass_partition (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j))
    (hbot : ∀ s, f (s, 0) = (g false s : M))
    (htop : ∀ s, f (s, 1) = (g true s : M)) (x : ℕ → ℝ) (n : ℕ) :
    rectangleClass L f g (x 0) (x (n + 1)) =
      ∑ i ∈ Finset.range (n + 1), rectangleClass L f g (x i) (x (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact rectangleClass_cut L f g hbot htop _ _ _

end JainFirst.StripPrism
