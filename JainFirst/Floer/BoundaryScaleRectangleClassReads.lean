module

public import JainFirst.Floer.BoundaryScaleTransversePrism
public import JainFirst.Floer.SignedSquareClass
public import JainFirst.StripPrismNativeCore
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.StripPrismSubdivisionCore
import all JainFirst.StripRelativeClassSquareCore

/-!
# Exact class readback on finite rectangles of a compactified strip

Affine simplices of a closed rectangle never read outside it. Consequently
clamping a map at the two cut positions, or replacing its entire exterior,
does not change that actual rectangle's integral labelled class. The full
clamped rectangle recovers the original signed compact-square class.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open scoped BigOperators Simplicial

namespace JainFirst.StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

attribute [local instance] moduleConvexSpace

private theorem weighted_mem_Icc {n : ℕ} (z : StdSimplex ℝ (Fin (n+1)))
    (v : Fin (n+1) → ℝ) {a b : ℝ} (h : ∀ i, v i ∈ Icc a b) :
    (∑ i, z.weights i * v i) ∈ Icc a b := by
  have hw : (∑ i : Fin (n+1), z.weights i) = 1 := by
    have H := z.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at H
    exact H
  constructor
  · calc
      a = ∑ i, z.weights i * a := by rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ ∑ i, z.weights i * v i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i).1 (z.weights_nonneg i)
  · calc
      (∑ i, z.weights i * v i) ≤ ∑ i, z.weights i * b :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i).2 (z.weights_nonneg i)
      _ = b := by rw [← Finset.sum_mul, hw, one_mul]

private theorem affineMap_mem_Icc_prod {n : ℕ} (z : StdSimplex ℝ (Fin (n+1)))
    (v : Fin (n+1) → ℝ × ℝ) {a b c d : ℝ}
    (hv : ∀ i, v i ∈ Icc a b ×ˢ Icc c d) :
    StdSimplex.affineMapMk v z ∈ Icc a b ×ˢ Icc c d := by
  rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
  constructor
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    exact weighted_mem_Icc z (fun i ↦ (v i).1) (fun i ↦ (hv i).1)
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    exact weighted_mem_Icc z (fun i ↦ (v i).2) (fun i ↦ (hv i).2)

/-- Agreement on the geometric finite rectangle suffices for equality of the
full labelled classes of its two restrictions. -/
theorem patchRectangleClass_congr_box {M O : Type} [TopologicalSpace M]
    (L : O → Set M) (l r : O) (f g : C(ℝ × ℝ, M)) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ z ∈ Icc a b ×ˢ Icc c d, f z = g z)
    (hf₀ : ∀ s, f (s,c) ∈ L l) (hf₁ : ∀ s, f (s,d) ∈ L r)
    (hg₀ : ∀ s, g (s,c) ∈ L l) (hg₁ : ∀ s, g (s,d) ∈ L r) :
    patchRectangleClass L l r f a b c d hf₀ hf₁ = patchRectangleClass L l r g a b c d hg₀ hg₁ := by
  have hC (v : Fin 3 → ℝ × ℝ) (hv : ∀ i, v i ∈ Icc a b ×ˢ Icc c d) :
      affineChain f v = affineChain g v := by
    unfold affineChain
    congr 1
    exact ContinuousMap.ext fun z ↦ h _ (affineMap_mem_Icc_prod z v hv)
  have hca : affineChain f ![(a,c),(b,c),(b,d)] = affineChain g ![(a,c),(b,c),(b,d)] :=
    hC _ (fun i ↦ by
      fin_cases i
      · exact ⟨left_mem_Icc.2 hab, left_mem_Icc.2 hcd⟩
      · exact ⟨right_mem_Icc.2 hab, left_mem_Icc.2 hcd⟩
      · exact ⟨right_mem_Icc.2 hab, right_mem_Icc.2 hcd⟩)
  have hcb : affineChain f ![(a,c),(a,d),(b,d)] = affineChain g ![(a,c),(a,d),(b,d)] :=
    hC _ (fun i ↦ by
      fin_cases i
      · exact ⟨left_mem_Icc.2 hab, left_mem_Icc.2 hcd⟩
      · exact ⟨left_mem_Icc.2 hab, right_mem_Icc.2 hcd⟩
      · exact ⟨right_mem_Icc.2 hab, right_mem_Icc.2 hcd⟩)
  have hTrace (j : O) (t : ℝ) (ht : t ∈ Icc c d)
      (hf : ∀ s, f (s,t) ∈ L j) (hg : ∀ s, g (s,t) ∈ L j) :
      affineChain (traceBoundary L j f t hf) ![a,b] = affineChain (traceBoundary L j g t hg) ![a,b] := by
    unfold affineChain
    congr 1
    apply ContinuousMap.ext
    intro z
    let w := StdSimplex.affineMapMk ![a,b] z
    have hw : w ∈ Icc a b := by
      change StdSimplex.affineMapMk ![a,b] z ∈ Icc a b
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      simp only [smul_eq_mul]
      exact weighted_mem_Icc z ![a,b] (fun i ↦ by fin_cases i; exact left_mem_Icc.2 hab; exact right_mem_Icc.2 hab)
    exact Subtype.ext (h (w,t) ⟨hw, ht⟩)
  unfold patchRectangleClass patchRectangleChain
  rw [hca, hcb, hTrace l c (left_mem_Icc.2 hcd) hf₀ hg₀, hTrace r d (right_mem_Icc.2 hcd) hf₁ hg₁]

/-- Time bounds zero and one recover the original geometric rectangle class. -/
theorem patchRectangleClass_eq_rectangleClass {M : Type} [TopologicalSpace M]
    (L : Bool → Set M) (f : C(ℝ × ℝ, M)) (a b : ℝ)
    (hf₀ : ∀ s, f (s,0) ∈ L false) (hf₁ : ∀ s, f (s,1) ∈ L true)
    (g : ∀ j, C(ℝ, L j)) (h₀ : ∀ s, f (s,0) = (g false s).val) (h₁ : ∀ s, f (s,1) = (g true s).val) :
    patchRectangleClass L false true f a b 0 1 hf₀ hf₁ = rectangleClass L f g a b := by
  have hL : traceBoundary L false f 0 hf₀ = g false := ContinuousMap.ext fun s ↦ Subtype.ext (h₀ s)
  have hR : traceBoundary L true f 1 hf₁ = g true := ContinuousMap.ext fun s ↦ Subtype.ext (h₁ s)
  unfold patchRectangleClass patchRectangleChain rectangleClass rectangleChain rectangleSides
  rw [hL, hR]

end JainFirst.StripPrism
