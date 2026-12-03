module

public import JainFirst.Pairwise.TrineNativeThomChainClass
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeLineWinding

/-!
# Thom evaluation of a closed family of actual squares

The original signed classes of a family of squares form a closed labelled
class when their complete end traces cancel. Actual determinant sections
then give a literal total-space lift. Its Thom class is the sum of the
original square Thom classes, so its integer winding is their winding sum.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomologicalComplex TauCeti
open scoped BigOperators unitInterval

namespace JainFirst.Pairwise.TrineThomChain

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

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

/-- Full cancellation of the actual end-section chains identifies the
canonical Thom image of the original closed class with the sum of the
actual square images. -/
theorem labelledThom_closedSquareFamily_homology
    (a b : ι) (F : J → C(Square, X))
    (hF₀ : ∀ i s, F i (s, 0) ∈ L a) (hF₁ : ∀ i s, F i (s, 1) ∈ L b)
    (B : (PolygonClass.boundary L).ker)
    (hclass : B.val = ∑ i, signedSquareClass L a b (F i) (hF₀ i) (hF₁ i))
    (f : J → (Q ⟶ T))
    (hpf : ∀ i q, (TopPair.Hom.fst (f i) q).proj = F i q)
    (hf₀ : ∀ i s, TopPair.Hom.fst (f i) (s, 0) =
      (⟨F i (s, 0), sec a (F i (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ i s, TopPair.Hom.fst (f i) (s, 1) =
      (⟨F i (s, 1), sec b (F i (s, 1))⟩ : C.TotalSpace))
    (hends : (∑ i, (squareVerticalChain (Y := V) (TopPair.Hom.fst (f i)).hom 1 -
      squareVerticalChain (Y := V) (TopPair.Hom.fst (f i)).hom 0)) = 0) :
    homologyMap (labelledThomChainMap L C sec hsec hnonzero) 2
        (closedLabelledHomologyLift L B) =
      ∑ i, TopPair.singularHomologyMap (f i) Zₘ 2 orientedSquareRelativeClass := by
  classical
  let c := ∑ i, squareTwoChain (F i)
  let l := ∑ i, squareLabelledSideChain L a b (F i) (hF₀ i) (hF₁ i)
  let z := ∑ i, squareTwoChain (Y := V) (TopPair.Hom.fst (f i)).hom
  have hc : PolygonClass.ofChains L c l = B.val := by
    rw [hclass]
    change PolygonClass.ofChains L c l =
      ∑ i, PolygonClass.ofChains L (squareTwoChain (F i))
        (squareLabelledSideChain L a b (F i) (hF₀ i) (hF₁ i))
    simp only [c, l, PolygonClass.ofChains, map_sum]
    rw [← Finset.sum_sub_distrib, map_sum]
  have hp : (SSet.chainComplexMap (TopCat.toSSet.map (lineBundleProjection C)) Zₘ).f 2 z = c := by
    simp only [z, c, map_sum, map_squareTwoChain]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg squareTwoChain
    exact ContinuousMap.ext (hpf i)
  have hb : (Cₛ V).d 2 1 z = (labelledSectionChainMap C L sec hsec).f 1 l := by
    simp only [z, l, map_sum, squareTwoChain_boundary,
      labelledSectionChainMap_squareSideChain C L sec hsec a b (F _) (hF₀ _) (hF₁ _)
        (TopPair.Hom.fst (f _)).hom (hf₀ _) (hf₁ _), Finset.sum_add_distrib]
    rw [hends, add_zero]
  have h := labelledThomOpclass_of_totalSpaceLift C L sec hsec hnonzero c l z hp hb
  apply (ModuleCat.mono_iff_injective ((Cᵣ T).homologyι 2)).mp inferInstance
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply,
    closedLabelledHomologyLift_class, ← hc, map_sum]
  simp_rw [map_orientedSquareRelativeClass_rep]
  simpa only [z, map_sum] using h

/-- The winding of the actual closed labelled sum is the sum of the
actual square-section windings. -/
theorem closedLabelledThomWinding_signedSquare_sum
    (a b : ι) (F : J → C(Square, X))
    (hF₀ : ∀ i s, F i (s, 0) ∈ L a) (hF₁ : ∀ i s, F i (s, 1) ∈ L b)
    (B : (PolygonClass.boundary L).ker)
    (hclass : B.val = ∑ i, signedSquareClass L a b (F i) (hF₀ i) (hF₁ i))
    (f : J → (Q ⟶ T))
    (hpf : ∀ i q, (TopPair.Hom.fst (f i) q).proj = F i q)
    (hf₀ : ∀ i s, TopPair.Hom.fst (f i) (s, 0) =
      (⟨F i (s, 0), sec a (F i (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ i s, TopPair.Hom.fst (f i) (s, 1) =
      (⟨F i (s, 1), sec b (F i (s, 1))⟩ : C.TotalSpace))
    (hends : (∑ i, (squareVerticalChain (Y := V) (TopPair.Hom.fst (f i)).hom 1 -
      squareVerticalChain (Y := V) (TopPair.Hom.fst (f i)).hom 0)) = 0) :
    closedLabelledThomWinding L C sec hsec hnonzero B =
      ∑ i, complexLineSectionWinding (f i) orientedSquareRelativeClass := by
  rw [closedLabelledThomWinding_eq,
    labelledThom_closedSquareFamily_homology C L sec hsec hnonzero a b F
      hF₀ hF₁ B hclass f hpf hf₀ hf₁ hends, map_sum]
  rfl

end JainFirst.Pairwise.TrineThomChain
