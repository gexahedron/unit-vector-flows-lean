module

public import JainFirst.LabelledThomLift
public import JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.RelativeEvaluationCore

/-!
# Thom representatives for a difference of actual squares

Two square sections with the prescribed horizontal boundary values and equal
vertical end values give a literal lift of the signed square difference to the
line bundle. The vertical chains cancel exactly. The canonical labelled Thom
map therefore sends the difference to the relative class of that lift.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomologicalComplex TauCeti
open JainFirst.Floer
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ
local notation "Square" => I × I

variable {Y : TopCat.{0}}

/-- The two oppositely signed triangles of a continuous square. -/
def squareTwoChain (F : C(Square, Y)) : (Cₛ Y).X 2 :=
  squareSimplexChain (F.comp squareLowerTriangle) -
    squareSimplexChain (F.comp squareUpperTriangle)

/-- A forward horizontal boundary chain. -/
def squareHorizontalChain (F : C(Square, Y)) (t : I) : (Cₛ Y).X 1 :=
  squareSimplexChain (F.comp (squareHorizontalEdge t))

/-- A forward vertical boundary chain. -/
def squareVerticalChain (F : C(Square, Y)) (s : I) : (Cₛ Y).X 1 :=
  squareSimplexChain (F.comp (squareVerticalEdge s))

theorem squareTwoChain_boundary (F : C(Square, Y)) :
    (Cₛ Y).d 2 1 (squareTwoChain F) =
      squareHorizontalChain F 0 - squareHorizontalChain F 1 +
        (squareVerticalChain F 1 - squareVerticalChain F 0) := by
  rw [squareTwoChain, map_sub, d_squareSimplexChain_two, d_squareSimplexChain_two]
  simp only [ContinuousMap.comp_assoc, squareLowerTriangle_face_zero,
    squareLowerTriangle_face_one, squareLowerTriangle_face_two,
    squareUpperTriangle_face_zero, squareUpperTriangle_face_one, squareUpperTriangle_face_two]
  change squareVerticalChain F 1 - squareSimplexChain (F.comp squareDiagonalEdge) +
    squareHorizontalChain F 0 -
      (squareHorizontalChain F 1 - squareSimplexChain (F.comp squareDiagonalEdge) +
        squareVerticalChain F 0) = _
  abel

theorem map_squareTwoChain {Z : TopCat.{0}} (f : Y ⟶ Z) (F : C(Square, Y)) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ).f 2 (squareTwoChain F) =
      squareTwoChain (f.hom.comp F) := by
  rw [squareTwoChain, map_sub, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain, squareTwoChain]
  rfl

variable {X : TopCat.{0}} {ι κ : Type} (C : VectorBundleCore ℂ X ℂ κ) (L : ι → Set X)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

local notation "V" => TopCat.of C.TotalSpace
local notation "T" => thomPair ℂ C.Fiber

/-- The actual two labelled side chains of a square. -/
def squareLabelledSideChain (a b : ι) (F : C(Square, X))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b) :
    (labelledChains X L).X 1 :=
  PolygonClass.side L a 1
      (simplexChain ((signedSquareSide L a F 0 hLower).comp orientedEdge)) -
    PolygonClass.side L b 1
      (simplexChain ((signedSquareSide L b F 1 hUpper).comp orientedEdge))

theorem labelledSectionChainMap_squareSideChain (a b : ι) (F : C(Square, X))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b)
    (f : C(Square, C.TotalSpace))
    (hf₀ : ∀ s, f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ s, f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace)) :
    (labelledSectionChainMap C L sec hsec).f 1
        (squareLabelledSideChain L a b F hLower hUpper) =
      squareHorizontalChain (Y := V) f 0 - squareHorizontalChain (Y := V) f 1 := by
  have he (j : ι) (t : I) (ht : ∀ s, F (s, t) ∈ L j)
      (hf : ∀ s, f (s, t) = (⟨F (s, t), sec j (F (s, t))⟩ : C.TotalSpace)) :
      (labelledSectionChainMap C L sec hsec).f 1
        (PolygonClass.side L j 1
          (simplexChain ((signedSquareSide L j F t ht).comp orientedEdge))) =
        squareHorizontalChain (Y := V) f t := by
    rw [← ModuleCat.comp_apply, side_labelledSectionChainMap]
    rw [ModuleCat.comp_apply]
    change (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom ⟨fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace), hsec j⟩)) Zₘ).f 1
      ((labelSingularInclusion L j).f 1
        (squareSimplexChain ((signedSquareSide L j F t ht).comp orientedEdge))) = _
    rw [labelSingularInclusion, chainComplexMap_squareSimplexChain,
      chainComplexMap_squareSimplexChain]
    apply congrArg squareSimplexChain
    apply ContinuousMap.ext
    intro q
    exact (hf (orientedEdge q)).symm
  rw [squareLabelledSideChain, map_sub, he a 0 hLower hf₀, he b 1 hUpper hf₁]

/-- Equal end sections make the actual four vertical boundary chains cancel. -/
theorem squareSectionDifference_boundary (a b : ι) (F G : C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b)
    (f g : C(Square, C.TotalSpace))
    (hf₀ : ∀ s, f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ s, f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace))
    (hg₀ : ∀ s, g (s, 0) = (⟨G (s, 0), sec a (G (s, 0))⟩ : C.TotalSpace))
    (hg₁ : ∀ s, g (s, 1) = (⟨G (s, 1), sec b (G (s, 1))⟩ : C.TotalSpace))
    (hl : ∀ t, f (0, t) = g (0, t)) (hr : ∀ t, f (1, t) = g (1, t)) :
    (Cₛ V).d 2 1 (squareTwoChain (Y := V) f - squareTwoChain (Y := V) g) =
      (labelledSectionChainMap C L sec hsec).f 1
        (squareLabelledSideChain L a b F hF₀ hF₁ -
          squareLabelledSideChain L a b G hG₀ hG₁) := by
  have hv (s : I) (hs : ∀ t, f (s, t) = g (s, t)) :
      squareVerticalChain (Y := V) f s = squareVerticalChain (Y := V) g s := by
    apply congrArg squareSimplexChain
    apply ContinuousMap.ext
    intro q
    exact hs (orientedEdge q)
  rw [map_sub, squareTwoChain_boundary, squareTwoChain_boundary, map_sub,
    labelledSectionChainMap_squareSideChain C L sec hsec a b F hF₀ hF₁ f hf₀ hf₁,
    labelledSectionChainMap_squareSideChain C L sec hsec a b G hG₀ hG₁ g hg₀ hg₁,
    hv 0 hl, hv 1 hr]
  abel

/-- The canonical labelled Thom image of the actual signed square difference
is represented by the difference of the two actual total-space squares. -/
theorem labelledThom_signedSquare_difference (a b : ι) (F G : C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b)
    (f g : C(Square, C.TotalSpace))
    (hpf : ∀ q, (f q).proj = F q) (hpg : ∀ q, (g q).proj = G q)
    (hf₀ : ∀ s, f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ s, f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace))
    (hg₀ : ∀ s, g (s, 0) = (⟨G (s, 0), sec a (G (s, 0))⟩ : C.TotalSpace))
    (hg₁ : ∀ s, g (s, 1) = (⟨G (s, 1), sec b (G (s, 1))⟩ : C.TotalSpace))
    (hl : ∀ t, f (0, t) = g (0, t)) (hr : ∀ t, f (1, t) = g (1, t)) :
    opcyclesMap (labelledThomChainMap L C sec hsec hnonzero) 2
      (signedSquareClass L a b F hF₀ hF₁ - signedSquareClass L a b G hG₀ hG₁) =
        (Cᵣ T).pOpcycles 2 (((T).singularChainComplexπ Zₘ).f 2
          (squareTwoChain (Y := V) f - squareTwoChain (Y := V) g)) := by
  have hc : signedSquareClass L a b F hF₀ hF₁ - signedSquareClass L a b G hG₀ hG₁ =
      PolygonClass.ofChains L (squareTwoChain F - squareTwoChain G)
        (squareLabelledSideChain L a b F hF₀ hF₁ -
          squareLabelledSideChain L a b G hG₀ hG₁) := by
    change PolygonClass.ofChains L (squareTwoChain F) (squareLabelledSideChain L a b F hF₀ hF₁) -
      PolygonClass.ofChains L (squareTwoChain G) (squareLabelledSideChain L a b G hG₀ hG₁) = _
    simp only [PolygonClass.ofChains, map_sub]
    abel
  rw [hc]
  apply labelledThomOpclass_of_totalSpaceLift C L sec hsec hnonzero
  · change (SSet.chainComplexMap (TopCat.toSSet.map (lineBundleProjection C)) Zₘ).f 2
      (squareTwoChain (Y := V) f - squareTwoChain (Y := V) g) = _
    rw [map_sub, map_squareTwoChain, map_squareTwoChain]
    apply congrArg₂ (· - ·)
    · apply congrArg squareTwoChain
      exact ContinuousMap.ext hpf
    · apply congrArg squareTwoChain
      exact ContinuousMap.ext hpg
  · exact squareSectionDifference_boundary C L sec hsec a b F G hF₀ hF₁ hG₀ hG₁
      f g hf₀ hf₁ hg₀ hg₁ hl hr

end JainFirst
