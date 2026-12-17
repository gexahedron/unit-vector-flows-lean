module

public import JainFirst.Floer.BoundaryScaleLowerPatchClassExcision
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore

/-!
# Orient a finite class rectangle with an actual unit square

The affine reader preserves the literal two signed triangles and both
labelled horizontal traces. In particular the rectangular piece of the
class difference is not a class in separate source conventions.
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
@[expose] def rectangleAffineRead (F : C(ℝ × ℝ,M)) (a b c d : ℝ) : C(Square,M) :=
  F.comp ⟨fun p ↦ (a+(b-a)*(p.1 : ℝ), c+(d-c)*(p.2 : ℝ)), by fun_prop⟩

/-- The actual oriented compact rectangle has exactly the signed class of its
affine simplices and its two labelled oriented traces. -/
theorem patchRectangleClass_eq_signedAffineRead (L : O → Set M) (l r : O)
    (F : C(ℝ × ℝ,M)) (a b c d : ℝ)
    (h₀ : ∀ s, F (s,c) ∈ L l) (h₁ : ∀ s, F (s,d) ∈ L r)
    (hF₀ : ∀ s, rectangleAffineRead F a b c d (s,0) ∈ L l)
    (hF₁ : ∀ s, rectangleAffineRead F a b c d (s,1) ∈ L r) :
    patchRectangleClass L l r F a b c d h₀ h₁ =
      signedSquareClass L l r (rectangleAffineRead F a b c d) hF₀ hF₁ := by
  let G := rectangleAffineRead F a b c d
  have hL : affineSimplex F ![(a,c),(b,c),(b,d)] = G.comp lowerTriangle := by
    ext z
    have H : (StdSimplex.affineMapMk ![(a,c),(b,c),(b,d)] z : ℝ × ℝ) =
        (a + (b-a)*(1-z.weights 0), c + (d-c)*z.weights 2) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(a,c),(b,c),(b,d)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext
      · change z.weights 0*a + z.weights 1*b + z.weights 2*b = a+(b-a)*(1-z.weights 0)
        linear_combination b * z.total_fin_three
      · change z.weights 0*c + z.weights 1*c + z.weights 2*d = c+(d-c)*z.weights 2
        linear_combination c * z.total_fin_three
    change F (StdSimplex.affineMapMk _ z) = F _
    rw [H]
    rfl
  have hU : affineSimplex F ![(a,c),(a,d),(b,d)] = G.comp upperTriangle := by
    ext z
    have H : (StdSimplex.affineMapMk ![(a,c),(a,d),(b,d)] z : ℝ × ℝ) =
        (a + (b-a)*z.weights 2, c + (d-c)*(1-z.weights 0)) := by
      rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
      change (∑ i : Fin 3, z.weights i • ![(a,c),(a,d),(b,d)] i) = _
      rw [Fin.sum_univ_three]
      apply Prod.ext
      · change z.weights 0*a + z.weights 1*a + z.weights 2*b = a+(b-a)*z.weights 2
        linear_combination a * z.total_fin_three
      · change z.weights 0*c + z.weights 1*d + z.weights 2*d = c+(d-c)*(1-z.weights 0)
        linear_combination d * z.total_fin_three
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
  have hB : affineSimplex (traceBoundary L l F c h₀) ![a,b] =
      (signedSquareSide L l G 0 hF₀).comp orientedEdge := by
    ext z
    change F (StdSimplex.affineMapMk _ z,c) = F (a+(b-a)*z.weights 1,c+(d-c)*((0 : CI) : ℝ))
    rw [hE]
    simp
  have hT : affineSimplex (traceBoundary L r F d h₁) ![a,b] =
      (signedSquareSide L r G 1 hF₁).comp orientedEdge := by
    ext z
    change F (StdSimplex.affineMapMk _ z,d) = F (a+(b-a)*z.weights 1,c+(d-c)*((1 : CI) : ℝ))
    rw [hE]
    simp
  simp only [patchRectangleClass, patchRectangleChain, signedSquareClass, affineChain, hL, hU, hB, hT]
  rfl

end JainFirst.StripPrism
