module

public import JainFirst.Pairwise.TrineNativeSignedBlockClass
public import JainFirst.Native.BlockClosedDeterminantMaslov
public import JainFirst.SquareThomWinding
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeLineWinding

/-!
# Determinant-line evaluation of an actual native strip chain

An equality of the original signed polygon classes gives an equality of
the determinant-line windings once the actual line sections agree at each
matched chord.  The proof works with the two oriented triangles of every
compactified square.  The vertical section chains telescope, and the radial
Thom prism identifies the resulting total-space lift with the original
labelled chain map.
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

/-- Telescoping uses the literal ordered end traces, including the first
and last faces. -/
theorem sum_end_differences {A : Type*} [AddCommGroup A] {N : ℕ}
    (left right : Fin (N + 1) → A)
    (hmatch : ∀ i : Fin N, right i.castSucc = left i.succ) :
    (∑ i, (right i - left i)) = right (Fin.last N) - left 0 := by
  rw [Finset.sum_sub_distrib]
  have hr := Fin.sum_univ_castSucc right
  have hl := Fin.sum_univ_succ left
  rw [hr, hl]
  have hm : (∑ i : Fin N, right i.castSucc) = ∑ i : Fin N, left i.succ :=
    Finset.sum_congr rfl fun i _ ↦ hmatch i
  rw [hm]
  abel

variable {X : TopCat.{0}} {ι κ J : Type} [Fintype J]
  (C : VectorBundleCore ℂ X ℂ κ) (L : ι → Set X)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

local notation "V" => TopCat.of C.TotalSpace
local notation "T" => thomPair ℂ C.Fiber

include hsec hnonzero in
/-- The original labelled class relation, together with cancellation of
the actual end-section chains, determines the full relative Thom classes.
No equality of Maslov or Fredholm indices is an input. -/
theorem signedSquare_thomClass_eq_sum
    (a b : ι) (F : C(Square, X)) (G : J → C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ i s, G i (s, 0) ∈ L a) (hG₁ : ∀ i s, G i (s, 1) ∈ L b)
    (hclass : signedSquareClass L a b F hF₀ hF₁ =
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
    TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass =
      ∑ i, TopPair.singularHomologyMap (g i) Zₘ 2 orientedSquareRelativeClass := by
  let c := squareTwoChain F - ∑ i, squareTwoChain (G i)
  let l := squareLabelledSideChain L a b F hF₀ hF₁ -
    ∑ i, squareLabelledSideChain L a b (G i) (hG₀ i) (hG₁ i)
  let z := squareTwoChain (Y := V) (TopPair.Hom.fst f).hom -
    ∑ i, squareTwoChain (Y := V) (TopPair.Hom.fst (g i)).hom
  have hc : PolygonClass.ofChains L c l = 0 := by
    have he : PolygonClass.ofChains L c l =
        signedSquareClass L a b F hF₀ hF₁ -
          ∑ i, signedSquareClass L a b (G i) (hG₀ i) (hG₁ i) := by
      change PolygonClass.ofChains L c l =
        PolygonClass.ofChains L (squareTwoChain F) (squareLabelledSideChain L a b F hF₀ hF₁) -
          ∑ i, PolygonClass.ofChains L (squareTwoChain (G i))
            (squareLabelledSideChain L a b (G i) (hG₀ i) (hG₁ i))
      simp only [c, l, PolygonClass.ofChains, map_sub, map_sum, Finset.sum_sub_distrib]
      abel
    rw [he, hclass, sub_self]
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
  rw [hc, map_zero] at h
  apply (ModuleCat.mono_iff_injective ((Cᵣ T).homologyι 2)).mp inferInstance
  rw [map_sum, map_orientedSquareRelativeClass_rep]
  simp_rw [map_orientedSquareRelativeClass_rep]
  apply sub_eq_zero.mp
  simpa only [z, map_sub, map_sum] using h.symm

include hsec hnonzero in
/-- Evaluating the actual Thom classes gives additivity of their genuine
line-section windings. -/
theorem signedSquare_winding_eq_sum
    (a b : ι) (F : C(Square, X)) (G : J → C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ i s, G i (s, 0) ∈ L a) (hG₁ : ∀ i s, G i (s, 1) ∈ L b)
    (hclass : signedSquareClass L a b F hF₀ hF₁ =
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
    complexLineSectionWinding f orientedSquareRelativeClass =
      ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass := by
  have h := signedSquare_thomClass_eq_sum C L sec hsec hnonzero a b F G
    hF₀ hF₁ hG₀ hG₁ hclass f g hpf hpg hf₀ hf₁ hg₀ hg₁ hends
  have he := congrArg (complexLineThomWinding (E := C.Fiber)) h
  simpa only [map_sum, complexLineSectionWinding, ConcreteCategory.comp_apply] using he

/-- Equality at every matched chord face implies the exact chain
cancellation needed above. -/
theorem squareVerticalChain_telescope {Y : TopCat.{0}} {N : ℕ}
    (f : C(Square, Y)) (g : Fin (N + 1) → C(Square, Y))
    (hleft : ∀ t, f (0, t) = g 0 (0, t))
    (hright : ∀ t, f (1, t) = g (Fin.last N) (1, t))
    (hmatch : ∀ i : Fin N, ∀ t, g i.castSucc (1, t) = g i.succ (0, t)) :
    squareVerticalChain f 1 - squareVerticalChain f 0 =
      ∑ i, (squareVerticalChain (g i) 1 - squareVerticalChain (g i) 0) := by
  have he (f g : C(Square, Y)) (a b : I) (h : ∀ t, f (a, t) = g (b, t)) :
      squareVerticalChain f a = squareVerticalChain g b := by
    apply congrArg squareSimplexChain
    apply ContinuousMap.ext
    intro q
    exact h (orientedEdge q)
  rw [sum_end_differences (fun i ↦ squareVerticalChain (g i) 0)
    (fun i ↦ squareVerticalChain (g i) 1)
    (fun i ↦ he _ _ _ _ (hmatch i)), he _ _ _ _ hleft, he _ _ _ _ hright]

end JainFirst.Pairwise.TrineThomChain
