module

public import JainFirst.Floer.BoundaryScaleTransversePrism
public import JainFirst.Floer.SignedSquareClassCore
import Mathlib.Tactic.LinearCombination
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore

/-!
# Native continuation middle rectangle on the original time interval

For this continuation seam only the actual closed time interval
`[0,1]` is read: the time coordinate and both carrier labels are
literally unchanged. This has no dependency on a boundary-disc cap,
its shear, or a partly constructed disc class.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Metric Set TauCeti
open scoped BigOperators

namespace JainFirst.StripPrism

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

attribute [local instance] moduleConvexSpace

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {M O : Type} [TopologicalSpace M]

/-- Pull a real rectangle with oriented corners back to the unit square. -/
@[expose] def physicalTimeRectangleRead (F : C(ℝ × ℝ,M)) (a b : ℝ) : C(Square,M) :=
  F.comp ⟨fun p ↦ (a+(b-a)*(p.1 : ℝ), (p.2 : ℝ)), by fun_prop⟩

/-- The actual oriented compact rectangle has exactly the signed class of its
affine simplices and its two labelled oriented traces. -/
theorem patchRectangleClass_eq_physicalTimeRectangleRead (L : O → Set M) (l r : O)
    (F : C(ℝ × ℝ,M)) (a b : ℝ)
    (h₀ : ∀ s, F (s,0) ∈ L l) (h₁ : ∀ s, F (s,1) ∈ L r)
    (hF₀ : ∀ s, physicalTimeRectangleRead F a b (s,0) ∈ L l)
    (hF₁ : ∀ s, physicalTimeRectangleRead F a b (s,1) ∈ L r) :
    patchRectangleClass L l r F a b 0 1 h₀ h₁ =
      signedSquareClass L l r (physicalTimeRectangleRead F a b) hF₀ hF₁ := by
  let G := physicalTimeRectangleRead F a b
  have hL : affineSimplex F ![(a,(0:ℝ)),(b,0),(b,1)] = G.comp lowerTriangle := by
    ext z
    have H : (StdSimplex.affineMapMk ![(a,(0:ℝ)),(b,0),(b,1)] z : ℝ × ℝ) =
        (a + (b-a)*(1-z.weights 0), z.weights 2) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(a,(0:ℝ)),(b,0),(b,1)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext
      · change z.weights 0*a + z.weights 1*b + z.weights 2*b = a+(b-a)*(1-z.weights 0)
        linear_combination b * z.total_fin_three
      · change z.weights 0*0 + z.weights 1*0 + z.weights 2*1 = z.weights 2
        simp
    change F (StdSimplex.affineMapMk _ z) = F _
    rw [H]
    rfl
  have hU : affineSimplex F ![(a,(0:ℝ)),(a,1),(b,1)] = G.comp upperTriangle := by
    ext z
    have H : (StdSimplex.affineMapMk ![(a,(0:ℝ)),(a,1),(b,1)] z : ℝ × ℝ) =
        (a + (b-a)*z.weights 2, 1-z.weights 0) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(a,(0:ℝ)),(a,1),(b,1)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext
      · change z.weights 0*a + z.weights 1*a + z.weights 2*b = a+(b-a)*z.weights 2
        linear_combination a * z.total_fin_three
      · change z.weights 0*0 + z.weights 1*1 + z.weights 2*1 = 1-z.weights 0
        linear_combination z.total_fin_three
    change F (StdSimplex.affineMapMk _ z) = F _
    rw [H]
    rfl
  have hE (z : StdSimplex ℝ (Fin 2)) : (StdSimplex.affineMapMk ![a,b] z : ℝ) =
      a + (b-a)*z.weights 1 := by
    rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
    change (∑ i : Fin 2, z.weights i • ![a,b] i) = _
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    linear_combination a * z.total_fin_two
  have hB : affineSimplex (traceBoundary L l F 0 h₀) ![a,b] =
      (signedSquareSide L l G 0 hF₀).comp orientedEdge := by
    ext z
    change F (StdSimplex.affineMapMk _ z,0) = F (a+(b-a)*z.weights 1,((0 : CI) : ℝ))
    rw [hE]
    simp
  have hT : affineSimplex (traceBoundary L r F 1 h₁) ![a,b] =
      (signedSquareSide L r G 1 hF₁).comp orientedEdge := by
    ext z
    change F (StdSimplex.affineMapMk _ z,1) = F (a+(b-a)*z.weights 1,((1 : CI) : ℝ))
    rw [hE]
    simp
  simp only [patchRectangleClass, patchRectangleChain, signedSquareClass, affineChain, hL, hU, hB, hT]
  rfl

end JainFirst.StripPrism

/-- info: 'JainFirst.StripPrism.patchRectangleClass_eq_physicalTimeRectangleRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripPrism.patchRectangleClass_eq_physicalTimeRectangleRead
