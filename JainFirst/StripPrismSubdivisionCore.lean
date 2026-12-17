module

public import Mathlib.Analysis.Normed.Module.Basic
public import JainFirst.StripCompactnessClassCore
public import JainFirst.StripRelativeClassSquareCore
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.RelativeEvaluationCore
import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology

/-!
# Geometric prisms for vertical strip cuts

Three affine tetrahedra compare a rectangle with its two vertical subrectangles.
The bottom and top triangle corrections live on their respective boundary labels.
Thus the construction applies to chord ends without collapsing either chord.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped Simplicial unitInterval

namespace JainFirst.StripPrism

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

@[instance_reducible] private def moduleConvexSpace
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ConvexSpace ℝ V := .ofModule

attribute [local instance] moduleConvexSpace

section Affine

variable {V M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]

/-- The singular simplex obtained by evaluating a map on an affine simplex. -/
def affineSimplex (f : C(V, M)) {n : ℕ} (v : Fin (n + 1) → V) :
    C(StdSimplex ℝ (Fin (n + 1)), M) :=
  f.comp ⟨StdSimplex.affineMapMk v, StdSimplex.continuous_of_affineMap _⟩

/-- The integral chain of an affine simplex evaluated by a continuous map. -/
def affineChain (f : C(V, M)) {n : ℕ} (v : Fin (n + 1) → V) : (Cₛ M).X n :=
  squareSimplexChain (affineSimplex f v)

private theorem affineSimplex_face (f : C(V, M)) {n : ℕ}
    (v : Fin (n + 2) → V) (i : Fin (n + 2)) :
    (affineSimplex f v).comp (simplexFace i) = affineSimplex f (v ∘ i.succAbove) := by
  ext x
  exact congrArg f (iConvexComb_map x i.succAbove v)

/-- The boundary of an affine triangle has its usual three oriented edges. -/
theorem d_affineChain_two (f : C(V, M)) (a b c : V) :
    (Cₛ M).d 2 1 (affineChain f ![a, b, c]) =
      affineChain f ![b, c] - affineChain f ![a, c] + affineChain f ![a, b] := by
  rw [affineChain, d_squareSimplexChain_two]
  simp only [affineSimplex_face]
  have h0 : ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] := by
    funext i; fin_cases i <;> rfl
  have h1 : ![a, b, c] ∘ (1 : Fin 3).succAbove = ![a, c] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2]
  rfl

/-- The boundary of an affine tetrahedron has its four oriented faces. -/
theorem d_affineChain_three (f : C(V, M)) (a b c d : V) :
    (Cₛ M).d 3 2 (affineChain f ![a, b, c, d]) =
      affineChain f ![b, c, d] - affineChain f ![a, c, d] +
        affineChain f ![a, b, d] - affineChain f ![a, b, c] := by
  rw [affineChain, d_squareSimplexChain, Fin.sum_univ_four]
  simp only [affineSimplex_face]
  have h0 : ![a, b, c, d] ∘ (0 : Fin 4).succAbove = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  have h1 : ![a, b, c, d] ∘ (1 : Fin 4).succAbove = ![a, c, d] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![a, b, c, d] ∘ (2 : Fin 4).succAbove = ![a, b, d] := by
    funext i; fin_cases i <;> rfl
  have h3 : ![a, b, c, d] ∘ (3 : Fin 4).succAbove = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3]
  change (1 : ℤ) • affineChain f ![b, c, d] +
      (-1 : ℤ) • affineChain f ![a, c, d] +
      (1 : ℤ) • affineChain f ![a, b, d] +
      (-1 : ℤ) • affineChain f ![a, b, c] = _
  simp only [one_smul, neg_one_zsmul]
  abel

end Affine

variable {M : Type} [TopologicalSpace M] (L : Bool → Set M)

/-- The ambient chain of a rectangle, allowing either orientation of the length interval. -/
def rectangleChain (f : C(ℝ × ℝ, M)) (a b : ℝ) : (Cₛ M).X 2 :=
  affineChain f ![(a, 0), (b, 0), (b, 1)] -
    affineChain f ![(a, 0), (a, 1), (b, 1)]

/-- The labelled lower and upper sides of a rectangle, with opposite orientations. -/
def rectangleSides (g : ∀ j, C(ℝ, L j)) (a b : ℝ) :
    (labelledChains (TopCat.of M) L).X 1 :=
  PolygonClass.side (X := TopCat.of M) L false 1 (affineChain (g false) ![a, b]) -
    PolygonClass.side (X := TopCat.of M) L true 1 (affineChain (g true) ![a, b])

/-- The labelled class carried by a rectangle and its two boundary curves. -/
def rectangleClass (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j)) (a b : ℝ) :
    PolygonClass (TopCat.of M) L :=
  PolygonClass.ofChains (X := TopCat.of M) L (rectangleChain f a b) (rectangleSides L g a b)

/-- The three ambient tetrahedra used for one vertical cut. -/
def cutAmbientPrism (f : C(ℝ × ℝ, M)) (a b c : ℝ) : (Cₛ M).X 3 :=
  -affineChain f ![(a, 0), (b, 0), (c, 0), (c, 1)] +
    affineChain f ![(a, 0), (b, 0), (b, 1), (c, 1)] -
    affineChain f ![(a, 0), (a, 1), (b, 1), (c, 1)]

/-- The two boundary triangles used for one vertical cut, retaining their labels. -/
def cutSidePrism (g : ∀ j, C(ℝ, L j)) (a b c : ℝ) :
    (labelledChains (TopCat.of M) L).X 2 :=
  PolygonClass.side (X := TopCat.of M) L false 2 (affineChain (g false) ![a, b, c]) -
    PolygonClass.side (X := TopCat.of M) L true 2 (affineChain (g true) ![a, b, c])

/-- The geometric labelled prism for a vertical rectangle cut. -/
def cutPrism (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j)) (a b c : ℝ) :
    (polygonComplex (TopCat.of M) L).X 3 :=
  inrX (labelledInclusion (TopCat.of M) L) 3 (cutAmbientPrism f a b c) -
    inlX (labelledInclusion (TopCat.of M) L) 2 3 rfl (cutSidePrism L g a b c)

private theorem affineChain_side {j : Bool} (f : C(ℝ × ℝ, M)) (g : C(ℝ, L j))
    (t : ℝ) (h : ∀ s, f (s, t) = (g s : M)) {n : ℕ} (v : Fin (n + 1) → ℝ) :
    affineChain f (fun i ↦ (v i, t)) =
      (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))) Zₘ).f n (affineChain g v) := by
  simp only [affineChain, chainComplexMap_squareSimplexChain]
  congr 1
  ext x
  change f (StdSimplex.affineMapMk (fun i ↦ (v i, t)) x) =
    (g (StdSimplex.affineMapMk v x) : M)
  have hx : StdSimplex.affineMapMk (fun i ↦ (v i, t)) x =
      (StdSimplex.affineMapMk v x, t) := by
    simp only [StdSimplex.affineMapMk_apply_eq_sum_of_fintype, Prod.smul_mk]
    apply Prod.ext
    · simp only [Prod.fst_sum]
    · simp only [Prod.snd_sum, smul_eq_mul, ← Finset.sum_mul]
      simp
  rw [hx, h]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
set_option warn.abelTransparency false in
/-- The boundary of the explicit cut prism is the original rectangle minus its two pieces. -/
theorem cutPrism_boundary (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j))
    (hbot : ∀ s, f (s, 0) = (g false s : M))
    (htop : ∀ s, f (s, 1) = (g true s : M))
    (a b c : ℝ) :
    (polygonComplex (TopCat.of M) L).d 3 2 (cutPrism L f g a b c) =
      (inrX (labelledInclusion (TopCat.of M) L) 2 (rectangleChain f a c) -
        inlX (labelledInclusion (TopCat.of M) L) 1 2 rfl (rectangleSides L g a c)) -
      ((inrX (labelledInclusion (TopCat.of M) L) 2 (rectangleChain f a b) -
        inlX (labelledInclusion (TopCat.of M) L) 1 2 rfl (rectangleSides L g a b)) +
      (inrX (labelledInclusion (TopCat.of M) L) 2 (rectangleChain f b c) -
        inlX (labelledInclusion (TopCat.of M) L) 1 2 rfl (rectangleSides L g b c))) := by
  have hside (j : Bool) :
      (labelledInclusion (TopCat.of M) L).f 2
        (PolygonClass.side (X := TopCat.of M) L j 2 (affineChain (g j) ![a, b, c])) =
        affineChain f ![(a, if j then 1 else 0), (b, if j then 1 else 0),
          (c, if j then 1 else 0)] := by
    rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
    have hv (t : ℝ) : (fun i ↦ (![a, b, c] i, t)) = ![(a, t), (b, t), (c, t)] := by
      funext i
      fin_cases i <;> rfl
    cases j
    · simpa only [hv, Bool.false_eq_true, ite_false] using
        (affineChain_side L f (g false) 0 hbot ![a, b, c]).symm
    · simpa only [hv, ite_true] using
        (affineChain_side L f (g true) 1 htop ![a, b, c]).symm
  have hdside (j : Bool) (v : (Cₛ (L j)).X 2) :
      (labelledChains (TopCat.of M) L).d 2 1
        (PolygonClass.side (X := TopCat.of M) L j 2 v) =
        PolygonClass.side (X := TopCat.of M) L j 1 ((Cₛ (L j)).d 2 1 v) :=
    ConcreteCategory.congr_hom
      ((CategoryTheory.Limits.Sigma.ι (fun j ↦ Cₛ (L j)) j).comm 2 1) v
  rw [cutPrism, cone_d_sub_succ]
  simp only [cutAmbientPrism, cutSidePrism, rectangleChain, rectangleSides, map_add,
    map_sub, map_neg, hdside, d_affineChain_two]
  rw [d_affineChain_three f, d_affineChain_three f, d_affineChain_three f, hside, hside]
  simp only [map_add, map_sub, Bool.false_eq_true, ite_false, ite_true]
  abel!

/-- Area, weights, and class labels add under a vertical cut of a geometric rectangle. -/
theorem rectangleClass_cut (f : C(ℝ × ℝ, M)) (g : ∀ j, C(ℝ, L j))
    (hbot : ∀ s, f (s, 0) = (g false s : M))
    (htop : ∀ s, f (s, 1) = (g true s : M))
    (a b c : ℝ) :
    rectangleClass L f g a c = rectangleClass L f g a b + rectangleClass L f g b c := by
  have hp := cutPrism_boundary L f g hbot htop a b c
  have hz := congrArg ((polygonComplex (TopCat.of M) L).pOpcycles 2) hp
  rw [← ModuleCat.comp_apply, d_pOpcycles] at hz
  simpa only [rectangleClass, PolygonClass.ofChains, ModuleCat.hom_zero, LinearMap.zero_apply,
    map_sub, map_add, sub_eq_zero] using hz.symm

end JainFirst.StripPrism
