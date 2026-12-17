module

public import JainFirst.Pairwise.TrineNativeThomChainClass
public import JainFirst.Native.BlockClosedDeterminantMaslov
public import JainFirst.SquareThomWinding
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeLineWinding

/-!
# Determinant-line evaluation of an actual native strip chain

The difference between one original square and a matched family is a closed
labelled class. The literal difference of their determinant-section squares
lifts that class to the total space. Its Thom winding is the corresponding
difference of their genuine section windings; the closed class need not vanish.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomologicalComplex TauCeti
open scoped BigOperators unitInterval

namespace JainFirst.Pairwise.TrineThomChain

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ
local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

variable {X : TopCat.{0}} {ι κ J : Type} [Fintype J]
  (C : VectorBundleCore ℂ X ℂ κ) (L : ι → Set X)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

local notation "V" => TopCat.of C.TotalSpace
local notation "T" => thomPair ℂ C.Fiber

/-- The actual closed difference class maps to the difference of the
original square Thom classes. No vanishing of the closed class is assumed. -/
theorem labelledThom_squareDifference_homology
    (a b : ι) (F : C(Square, X)) (G : J → C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ i s, G i (s, 0) ∈ L a) (hG₁ : ∀ i s, G i (s, 1) ∈ L b)
    (B : (PolygonClass.boundary L).ker)
    (hclass : B.val = signedSquareClass L a b F hF₀ hF₁ -
      ∑ i, signedSquareClass L a b (G i) (hG₀ i) (hG₁ i))
    (f : Q ⟶ T) (g : J → (Q ⟶ T))
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = F q)
    (hpg : ∀ i q, (TopPair.Hom.fst (g i) q).proj = G i q)
    (hf₀ : ∀ s, TopPair.Hom.fst f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ s, TopPair.Hom.fst f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace))
    (hg₀ : ∀ i s, TopPair.Hom.fst (g i) (s, 0) = (⟨G i (s, 0), sec a (G i (s, 0))⟩ : C.TotalSpace))
    (hg₁ : ∀ i s, TopPair.Hom.fst (g i) (s, 1) = (⟨G i (s, 1), sec b (G i (s, 1))⟩ : C.TotalSpace))
    (hends : squareVerticalChain (Y := V) (TopPair.Hom.fst f).hom 1 -
        squareVerticalChain (Y := V) (TopPair.Hom.fst f).hom 0 =
      ∑ i, (squareVerticalChain (Y := V) (TopPair.Hom.fst (g i)).hom 1 -
        squareVerticalChain (Y := V) (TopPair.Hom.fst (g i)).hom 0)) :
    homologyMap (labelledThomChainMap L C sec hsec hnonzero) 2
        (closedLabelledHomologyLift L B) =
      TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass -
        ∑ i, TopPair.singularHomologyMap (g i) Zₘ 2 orientedSquareRelativeClass := by
  classical
  let c := squareTwoChain F - ∑ i, squareTwoChain (G i)
  let l := squareLabelledSideChain L a b F hF₀ hF₁ -
    ∑ i, squareLabelledSideChain L a b (G i) (hG₀ i) (hG₁ i)
  let z := squareTwoChain (Y := V) (TopPair.Hom.fst f).hom -
    ∑ i, squareTwoChain (Y := V) (TopPair.Hom.fst (g i)).hom
  have hc : PolygonClass.ofChains L c l = B.val := by
    have he : PolygonClass.ofChains L c l =
        signedSquareClass L a b F hF₀ hF₁ -
          ∑ i, signedSquareClass L a b (G i) (hG₀ i) (hG₁ i) := by
      change PolygonClass.ofChains L c l =
        PolygonClass.ofChains L (squareTwoChain F) (squareLabelledSideChain L a b F hF₀ hF₁) -
          ∑ i, PolygonClass.ofChains L (squareTwoChain (G i))
            (squareLabelledSideChain L a b (G i) (hG₀ i) (hG₁ i))
      simp only [c, l, PolygonClass.ofChains, map_sub, map_sum, Finset.sum_sub_distrib]
      abel
    exact he.trans hclass.symm
  have hp : (SSet.chainComplexMap (TopCat.toSSet.map (lineBundleProjection C)) Zₘ).f 2 z = c := by
    dsimp only [z, c]
    rw [map_sub, map_sum, map_squareTwoChain]
    congr 1
    · apply congrArg squareTwoChain
      exact ContinuousMap.ext hpf
    · apply Finset.sum_congr rfl
      intro i _
      rw [map_squareTwoChain]
      apply congrArg squareTwoChain
      exact ContinuousMap.ext (hpg i)
  have hb : (Cₛ V).d 2 1 z = (labelledSectionChainMap C L sec hsec).f 1 l := by
    simp only [z, l, map_sub, map_sum, squareTwoChain_boundary,
      labelledSectionChainMap_squareSideChain C L sec hsec a b F hF₀ hF₁
        (TopPair.Hom.fst f).hom hf₀ hf₁,
      labelledSectionChainMap_squareSideChain C L sec hsec a b (G _) (hG₀ _) (hG₁ _)
        (TopPair.Hom.fst (g _)).hom (hg₀ _) (hg₁ _), Finset.sum_add_distrib]
    rw [← hends]
    exact add_sub_add_right_eq_sub _ _ _
  have h := labelledThomOpclass_of_totalSpaceLift C L sec hsec hnonzero c l z hp hb
  apply (ModuleCat.mono_iff_injective ((Cᵣ T).homologyι 2)).mp inferInstance
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply,
    closedLabelledHomologyLift_class, ← hc, map_sub, map_sum]
  simp_rw [map_orientedSquareRelativeClass_rep]
  simpa only [z, map_sub, map_sum] using h

/-- The Thom winding of an actual closed difference is the difference of
the genuine square-section windings. -/
theorem closedLabelledThomWinding_signedSquare_sub_sum
    (a b : ι) (F : C(Square, X)) (G : J → C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ i s, G i (s, 0) ∈ L a) (hG₁ : ∀ i s, G i (s, 1) ∈ L b)
    (B : (PolygonClass.boundary L).ker)
    (hclass : B.val = signedSquareClass L a b F hF₀ hF₁ -
      ∑ i, signedSquareClass L a b (G i) (hG₀ i) (hG₁ i))
    (f : Q ⟶ T) (g : J → (Q ⟶ T))
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = F q)
    (hpg : ∀ i q, (TopPair.Hom.fst (g i) q).proj = G i q)
    (hf₀ : ∀ s, TopPair.Hom.fst f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ s, TopPair.Hom.fst f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace))
    (hg₀ : ∀ i s, TopPair.Hom.fst (g i) (s, 0) = (⟨G i (s, 0), sec a (G i (s, 0))⟩ : C.TotalSpace))
    (hg₁ : ∀ i s, TopPair.Hom.fst (g i) (s, 1) = (⟨G i (s, 1), sec b (G i (s, 1))⟩ : C.TotalSpace))
    (hends : squareVerticalChain (Y := V) (TopPair.Hom.fst f).hom 1 -
        squareVerticalChain (Y := V) (TopPair.Hom.fst f).hom 0 =
      ∑ i, (squareVerticalChain (Y := V) (TopPair.Hom.fst (g i)).hom 1 -
        squareVerticalChain (Y := V) (TopPair.Hom.fst (g i)).hom 0)) :
    closedLabelledThomWinding L C sec hsec hnonzero B =
      complexLineSectionWinding f orientedSquareRelativeClass -
        ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass := by
  rw [closedLabelledThomWinding_eq,
    labelledThom_squareDifference_homology C L sec hsec hnonzero a b F G
      hF₀ hF₁ hG₀ hG₁ B hclass f g hpf hpg hf₀ hf₁ hg₀ hg₁ hends, map_sub, map_sum]
  rfl

end JainFirst.Pairwise.TrineThomChain
