module

public import JainFirst.StripPrismSubdivisionCore
import all JainFirst.StripPrismSubdivisionCore
import all JainFirst.RelativeEvaluationCore

/-!
# Transverse excision for the exact labelled class of a changed strip patch

A horizontal cut changes the parametrization of the two vertical paths.
Its two boundary triangles are therefore not discarded on one rectangle.
For the difference of two actual maps agreeing on those paths, they cancel
literally. The remaining explicit affine prism gives the exact difference
of the two labelled patch classes, retaining the actual middle label.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators Simplicial

namespace JainFirst.StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

attribute [local instance] moduleConvexSpace

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

variable {M O : Type} [TopologicalSpace M]

/-- The oriented ambient rectangle with arbitrary finite transverse bounds. -/
def patchRectangleChain (f : C(ℝ × ℝ, M)) (a b c d : ℝ) : (Cₛ M).X 2 :=
  affineChain f ![(a, c), (b, c), (b, d)] -
    affineChain f ![(a, c), (a, d), (b, d)]

private def traceBoundary (L : O → Set M) (l : O) (f : C(ℝ × ℝ, M))
    (t : ℝ) (hf : ∀ s, f (s, t) ∈ L l) : C(ℝ, L l) :=
  ⟨fun s ↦ ⟨f (s, t), hf s⟩,
    (f.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The labelled chain class carried by the actual rectangular patch. -/
def patchRectangleClass (L : O → Set M) (l r : O) (f : C(ℝ × ℝ, M))
    (a b c d : ℝ) (hL : ∀ s, f (s, c) ∈ L l) (hR : ∀ s, f (s, d) ∈ L r) :
    PolygonClass (TopCat.of M) L :=
  PolygonClass.ofChains (X := TopCat.of M) L (patchRectangleChain f a b c d)
    (PolygonClass.side (X := TopCat.of M) L l 1 (affineChain (traceBoundary L l f c hL) ![a,b]) -
      PolygonClass.side (X := TopCat.of M) L r 1 (affineChain (traceBoundary L r f d hR) ![a,b]))

private def transverseCutPrism (f : C(ℝ × ℝ, M)) (a b c m d : ℝ) : (Cₛ M).X 3 :=
  affineChain f ![(a,c), (a,m), (a,d), (b,d)] -
    affineChain f ![(a,c), (a,m), (b,m), (b,d)] +
    affineChain f ![(a,c), (b,c), (b,m), (b,d)]

private theorem d_transverseCutPrism (f : C(ℝ × ℝ, M)) (a b c m d : ℝ) :
    (Cₛ M).d 3 2 (transverseCutPrism f a b c m d) =
      patchRectangleChain f a b c d -
        (patchRectangleChain f a b c m + patchRectangleChain f a b m d) +
      (affineChain f ![(b,c), (b,m), (b,d)] - affineChain f ![(a,c), (a,m), (a,d)]) := by
  simp only [transverseCutPrism, patchRectangleChain, map_add, map_sub, d_affineChain_three]
  abel

private theorem affineChain_vertical_congr (f g : C(ℝ × ℝ, M)) (x : ℝ)
    (h : ∀ t, f (x,t) = g (x,t)) (c m d : ℝ) :
    affineChain f ![(x,c), (x,m), (x,d)] = affineChain g ![(x,c), (x,m), (x,d)] := by
  unfold affineChain
  congr 1
  apply ContinuousMap.ext
  intro z
  let w := StdSimplex.affineMapMk ![(x,c), (x,m), (x,d)] z
  have hw : w.1 = x := by
    change (StdSimplex.affineMapMk ![(x,c), (x,m), (x,d)] z : ℝ × ℝ).1 = x
    rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
    have he (i : Fin 3) : (![ (x,c), (x,m), (x,d) ] i : ℝ × ℝ).1 = x := by
      fin_cases i <;> rfl
    rw [Prod.fst_sum]
    simp only [Prod.smul_fst, he, smul_eq_mul, ← Finset.sum_mul]
    have ht : (∑ i : Fin 3, z.weights i) = 1 := by
      rw [Fin.sum_univ_three]
      exact z.total_fin_three
    rw [ht, one_mul]
  change f w = g w
  have he : w = (x, w.2) := Prod.ext hw rfl
  rw [he]
  exact h w.2

/-- For changes supported away from the two vertical cut traces, a real
horizontal cut adds the signed integral *difference* of the actual maps.
The true boundary triangles on those traces cancel instead of being omitted.
This is the topological excision needed to isolate a local boundary patch. -/
theorem patchRectangleClass_diff_transverse_cut (L : O → Set M) (l j r : O)
    (f g : C(ℝ × ℝ, M)) (a b c m d : ℝ)
    (hA : ∀ t, f (a,t) = g (a,t)) (hB : ∀ t, f (b,t) = g (b,t))
    (hf₀ : ∀ s, f (s,c) ∈ L l) (hf₁ : ∀ s, f (s,m) ∈ L j) (hf₂ : ∀ s, f (s,d) ∈ L r)
    (hg₀ : ∀ s, g (s,c) ∈ L l) (hg₁ : ∀ s, g (s,m) ∈ L j) (hg₂ : ∀ s, g (s,d) ∈ L r) :
    patchRectangleClass L l r f a b c d hf₀ hf₂ - patchRectangleClass L l r g a b c d hg₀ hg₂ =
      (patchRectangleClass L l j f a b c m hf₀ hf₁ - patchRectangleClass L l j g a b c m hg₀ hg₁) +
      (patchRectangleClass L j r f a b m d hf₁ hf₂ - patchRectangleClass L j r g a b m d hg₁ hg₂) := by
  have hD : (Cₛ M).d 3 2 (transverseCutPrism f a b c m d - transverseCutPrism g a b c m d) =
      patchRectangleChain f a b c d - patchRectangleChain g a b c d -
        ((patchRectangleChain f a b c m - patchRectangleChain g a b c m) +
          (patchRectangleChain f a b m d - patchRectangleChain g a b m d)) := by
    rw [map_sub, d_transverseCutPrism, d_transverseCutPrism,
      affineChain_vertical_congr f g a hA, affineChain_vertical_congr f g b hB]
    abel
  let φ := labelledInclusion (TopCat.of M) L
  have hPrism : (polygonComplex (TopCat.of M) L).d 3 2
      (inrX φ 3 (transverseCutPrism f a b c m d - transverseCutPrism g a b c m d)) =
      inrX φ 2 ((Cₛ M).d 3 2 (transverseCutPrism f a b c m d - transverseCutPrism g a b c m d)) :=
    ConcreteCategory.congr_hom (inrX_d φ 3 2) _
  have hClass := congrArg ((polygonComplex (TopCat.of M) L).pOpcycles 2) hPrism
  rw [← ModuleCat.comp_apply, d_pOpcycles, hD] at hClass
  have hC : (polygonComplex (TopCat.of M) L).pOpcycles 2
      (inrX φ 2 (patchRectangleChain f a b c d) - inrX φ 2 (patchRectangleChain g a b c d) -
        ((inrX φ 2 (patchRectangleChain f a b c m) - inrX φ 2 (patchRectangleChain g a b c m)) +
          (inrX φ 2 (patchRectangleChain f a b m d) - inrX φ 2 (patchRectangleChain g a b m d)))) = 0 := by
    simpa only [map_sub, map_add, ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero] using hClass.symm
  apply sub_eq_zero.mp
  rw [← hC]
  simp only [patchRectangleClass, PolygonClass.ofChains, map_sub, map_add, φ]
  abel

end JainFirst.StripPrism
