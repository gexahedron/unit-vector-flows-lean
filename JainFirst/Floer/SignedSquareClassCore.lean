module

public import JainFirst.Floer.SimplexEdgeCore
public import JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.StripRelativeClassSquareCore

/-! The signed integral class of the actual compact square with its two
independently labelled horizontal sides. -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped Simplicial

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ
local notation "Square" => ChordInterval × ChordInterval

variable {Y O W A : Type} [TopologicalSpace Y] [TopologicalSpace W]

private theorem side_d {Y O : Type} [TopologicalSpace Y] (A : O → Set Y) (i : O)
    (l : (Cₛ (A i)).X 1) :
    (labelledChains (TopCat.of Y) A).d 1 0 (PolygonClass.side (X := TopCat.of Y) A i 1 l) =
      PolygonClass.side (X := TopCat.of Y) A i 0 ((Cₛ (A i)).d 1 0 l) :=
  ConcreteCategory.congr_hom ((Sigma.ι (fun j ↦ Cₛ (A j)) i).comm 1 0) l

private theorem inclusion_side_simplex {Y O : Type} [TopologicalSpace Y] (A : O → Set Y)
    (i : O) (side : C(ChordInterval, A i)) :
    (labelledInclusion (TopCat.of Y) A).f 1
        (PolygonClass.side (X := TopCat.of Y) A i 1 (simplexChain (side.comp orientedEdge))) =
      simplexChain ((ContinuousMap.subtypeVal (A i)).comp (side.comp orientedEdge)) := by
  rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
  exact chainComplexMap_squareSimplexChain _ _

@[expose] def signedSquareSide (L : O → Set Y) (a : O) (F : C(Square, Y))
    (t : ChordInterval) (h : ∀ s, F (s, t) ∈ L a) : C(ChordInterval, L a) :=
  ⟨fun s ↦ ⟨F (s, t), h s⟩,
    (F.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

@[expose] def signedSquareEnd (F : C(Square, Y)) (s : ChordInterval) : C(ChordInterval, Y) :=
  ⟨fun t ↦ F (s, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The square class with the actual lower triangle minus the upper
triangle, and the lower labelled horizontal edge minus the upper one. -/
@[expose] def signedSquareClass (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b) :
    PolygonClass (TopCat.of Y) L :=
  PolygonClass.ofChains (X := TopCat.of Y) L
    (simplexChain (F.comp lowerTriangle) - simplexChain (F.comp upperTriangle))
    (PolygonClass.side (X := TopCat.of Y) L a 1
      (simplexChain ((signedSquareSide L a F 0 hLower).comp orientedEdge)) -
      PolygonClass.side (X := TopCat.of Y) L b 1
        (simplexChain ((signedSquareSide L b F 1 hUpper).comp orientedEdge)))

private theorem square_ambient_boundary (F : C(Square, Y)) :
    (Cₛ Y).d 2 1
      (simplexChain (F.comp lowerTriangle) - simplexChain (F.comp upperTriangle)) =
      simplexChain (F.comp (squareHorizontalEdge 0)) -
        simplexChain (F.comp (squareHorizontalEdge 1)) +
        (simplexChain ((signedSquareEnd F 1).comp orientedEdge) -
          simplexChain ((signedSquareEnd F 0).comp orientedEdge)) := by
  have h (s : ChordInterval) :
      (F.comp (squareVerticalEdge s)) = (signedSquareEnd F s).comp orientedEdge := by
    ext q
    rfl
  change (Cₛ Y).d 2 1
    (squareSimplexChain (X := TopCat.of Y) (F.comp squareLowerTriangle) -
      squareSimplexChain (X := TopCat.of Y) (F.comp squareUpperTriangle)) = _
  rw [map_sub, d_squareSimplexChain_two, d_squareSimplexChain_two]
  simp only [ContinuousMap.comp_assoc, squareLowerTriangle_face_zero, squareLowerTriangle_face_one,
    squareLowerTriangle_face_two, squareUpperTriangle_face_zero, squareUpperTriangle_face_one,
    squareUpperTriangle_face_two]
  change simplexChain (F.comp (squareVerticalEdge 1)) -
      simplexChain (F.comp squareDiagonalEdge) + simplexChain (F.comp (squareHorizontalEdge 0)) -
      (simplexChain (F.comp (squareHorizontalEdge 1)) -
        simplexChain (F.comp squareDiagonalEdge) + simplexChain (F.comp (squareVerticalEdge 0))) = _
  rw [h 1, h 0]
  abel

private theorem inclusion_squareSide (L : O → Set Y) (a : O) (F : C(Square, Y))
    (t : ChordInterval) (h : ∀ s, F (s, t) ∈ L a) :
    (labelledInclusion (TopCat.of Y) L).f 1
      (PolygonClass.side (X := TopCat.of Y) L a 1
        (simplexChain ((signedSquareSide L a F t h).comp orientedEdge))) =
      simplexChain (F.comp (squareHorizontalEdge t)) := by
  rw [inclusion_side_simplex]
  congr 1

/-- The boundary uses the literal forward right edge minus the literal
forward left edge, together with the two original labelled endpoint pairs. -/
theorem signedSquareClass_boundary (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b) :
    PolygonClass.boundary (X := TopCat.of Y) L (signedSquareClass L a b F hLower hUpper) =
      inrX (labelledInclusion (TopCat.of Y) L) 1
        (simplexChain ((signedSquareEnd F 1).comp orientedEdge) -
          simplexChain ((signedSquareEnd F 0).comp orientedEdge)) +
      inlX (labelledInclusion (TopCat.of Y) L) 0 1 rfl
        (PolygonClass.side (X := TopCat.of Y) L a 0
          (simplexChain (ContinuousMap.const _ (signedSquareSide L a F 0 hLower 1)) -
            simplexChain (ContinuousMap.const _ (signedSquareSide L a F 0 hLower 0))) -
          PolygonClass.side (X := TopCat.of Y) L b 0
            (simplexChain (ContinuousMap.const _ (signedSquareSide L b F 1 hUpper 1)) -
              simplexChain (ContinuousMap.const _ (signedSquareSide L b F 1 hUpper 0)))) := by
  rw [signedSquareClass, PolygonClass.boundary_ofChains, square_ambient_boundary]
  simp only [map_sub, map_add]
  rw [inclusion_squareSide L a F 0 hLower, inclusion_squareSide L b F 1 hUpper,
    side_d (Y := Y) L a _, side_d (Y := Y) L b _, d_simplexChain_path, d_simplexChain_path]
  simp only [map_sub]
  abel

/-- Push a square class along its actual map and its two labelled sides. -/
theorem signedSquareClass_map (L : O → Set Y) (K : A → Set W)
    (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b)
    (f : TopCat.of Y ⟶ TopCat.of W) (ρ : O → A)
    (hf : ∀ i, MapsTo f (L i) (K (ρ i))) :
    PolygonClass.map L K f ρ hf (signedSquareClass L a b F hLower hUpper) =
      signedSquareClass K (ρ a) (ρ b) (f.hom.comp F)
        (fun s ↦ hf a (hLower s)) (fun s ↦ hf b (hUpper s)) := by
  rw [signedSquareClass, signedSquareClass, PolygonClass.map_ofChains]
  simp only [map_sub]
  rw [PolygonClass.labelledMap_side (X := TopCat.of Y) (Y := TopCat.of W) L K f ρ hf a 1,
    PolygonClass.labelledMap_side (X := TopCat.of Y) (Y := TopCat.of W) L K f ρ hf b 1]
  have hg {X Z : TopCat.{0}} (g : X ⟶ Z) {n : ℕ}
      (u : C(StdSimplex ℝ (Fin (n + 1)), X)) :
      (𝔐 g).f n (simplexChain u) = simplexChain (g.hom.comp u) :=
    chainComplexMap_squareSimplexChain g u
  rw [hg, hg, hg, hg]
  rfl

end JainFirst.Floer
