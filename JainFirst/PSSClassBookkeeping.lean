module

public import JainFirst.RelativeEvaluation
public import JainFirst.LaurentPearl
import all JainFirst.RelativeEvaluation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Relative classes at a pearl--Floer junction

Fix the same reference cap at every occurrence of an intermediate chord. Its contributions
then cancel before applying any coefficient homomorphism. The statements below concern chains
and their classes, not the analytic assertion that a PSS gluing has these chains. In particular,
the last assertion still requires a compatible triangulation or a relative homotopy comparing
the analytic gluing with the chain sum.

`PolygonClass` includes open end data; it is not ordinary relative homology. Capping kills
those end data. The additive cancellation applies both in this group and in relative homology
once the resulting closed class has been identified there.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.PSS

section Capping

variable {Γ E A : Type*} [AddCommGroup Γ] [AddCommGroup E] [AddCommGroup A]

/-- The capped class with the incoming reference cap added and the outgoing cap removed. -/
def cappedClass (incoming piece outgoing : Γ) : Γ := incoming + piece - outgoing

/-- The shared reference cap cancels in a broken configuration, including a PSS junction. -/
theorem cappedClass_glue (r₀ r₁ r₂ u v : Γ) :
    cappedClass r₀ u r₁ + cappedClass r₁ v r₂ = cappedClass r₀ (u + v) r₂ := by
  unfold cappedClass
  abel

/-- If a piece has outgoing minus incoming end data, the capped class is closed. -/
theorem boundary_cappedClass (boundary : Γ →+ E) (r₀ r₁ u e₀ e₁)
    (hr₀ : boundary r₀ = e₀) (hr₁ : boundary r₁ = e₁)
    (hu : boundary u = e₁ - e₀) : boundary (cappedClass r₀ u r₁) = 0 := by
  simp only [cappedClass, map_sub, map_add, hr₀, hr₁, hu]
  abel

/-- Every additive class evaluation, in particular area or Maslov index, respects capping
and gluing. No assertion identifying a perturbed PSS energy with area is made here. -/
theorem evaluation_cappedClass_glue (a : Γ →+ A) (r₀ r₁ r₂ u v : Γ) :
    a (cappedClass r₀ (u + v) r₂) =
      a (cappedClass r₀ u r₁) + a (cappedClass r₁ v r₂) := by
  rw [← cappedClass_glue r₀ r₁ r₂ u v, map_add]

/-- A multiplicative relative character respects gluing of capped pieces. -/
theorem weight_cappedClass_glue {K : Type*} [CommRing K] (w : Γ →+ Additive Kˣ)
    (r₀ r₁ r₂ u v : Γ) :
    Additive.toMul (w (cappedClass r₀ (u + v) r₂)) =
      Additive.toMul (w (cappedClass r₀ u r₁)) *
        Additive.toMul (w (cappedClass r₁ v r₂)) := by
  rw [evaluation_cappedClass_glue w r₀ r₁ r₂ u v, toMul_add]

/-- One class monomial for each piece multiplies to the monomial of the glued capped class. -/
theorem monomial_cappedClass_glue {R : Type*} [Semiring R] (r₀ r₁ r₂ u v : Γ) :
    AddMonoidAlgebra.single (cappedClass r₀ u r₁) (1 : R) *
        AddMonoidAlgebra.single (cappedClass r₁ v r₂) 1 =
      AddMonoidAlgebra.single (cappedClass r₀ (u + v) r₂) 1 := by
  rw [AddMonoidAlgebra.single_mul_single, one_mul, cappedClass_glue]

end Capping

section Junction

variable {ι : Type} {X : TopCat.{0}} (L : ι → Set X)

local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj Y) (ModuleCat.of ℤ ℤ)

/-- At a junction described by a sum of ambient and labelled side chains, the total class
is exactly the sum. The seam has no extra class contribution in this chain model. -/
theorem junction_class (c c' : (Cₛ X).X 2) (l l' : (labelledChains X L).X 1) :
    PolygonClass.ofChains L (c + c') (l + l') =
      PolygonClass.ofChains L c l + PolygonClass.ofChains L c' l' :=
  PolygonClass.ofChains_add L c c' l l'

/-- A capped polygon with zero end data determines a unique homology class of the labelled
mapping cone. Passing to the ordinary pair additionally requires forgetting duplicate labels. -/
theorem exists_unique_closedClass (u : PolygonClass X L)
    (hu : PolygonClass.boundary L u = 0) :
    ∃! B : (polygonComplex X L).homology 2,
      (polygonComplex X L).homologyι 2 B = u := by
  let C := polygonComplex X L
  let S := ShortComplex.mk (C.homologyι 2) (C.fromOpcycles 2 1)
    (C.homologyι_comp_fromOpcycles 2 1)
  have hex : S.Exact :=
    S.exact_of_f_is_kernel (C.homologyIsKernel 2 1 (by simp))
  have hu' : (C.fromOpcycles 2 1).hom u = 0 := by
    simpa only [PolygonClass.boundary, C] using hu
  obtain ⟨B, hB⟩ := (ShortComplex.moduleCat_exact_iff S).mp hex u hu'
  refine ⟨B, hB, fun B' hB' ↦ ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι 2)).mp inferInstance
  exact hB'.trans hB.symm

/-- Attaching the pearl disc at a PSS junction preserves the open chord end data. -/
theorem pearlJunction_boundary (u : PolygonClass X L) (j : ι)
    (B : ↥((TopPair.ofSubset (L j)).singularHomology (ModuleCat.of ℤ ℤ) 2)) :
    PolygonClass.boundary L (u + PolygonClass.disc L j B) = PolygonClass.boundary L u := by
  rw [map_add, PolygonClass.boundary_disc, add_zero]

/-- The common polygon evaluation gives precisely the brane weight of the attached pearl
disc, multiplied by the PSS piece weight. -/
theorem pearlJunction_weight {K : Type} [Field K]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) X}
    (β : ∀ j, BackgroundBrane (TopPair.ofSubset (L j))
      (ModuleCat.of ℤ (Additive Kˣ)) χ)
    (u : PolygonClass X L) (j : ι)
    (B : ↥((TopPair.ofSubset (L j)).singularHomology (ModuleCat.of ℤ ℤ) 2)) :
    (Additive.toMul (PolygonClass.evaluate L β (u + PolygonClass.disc L j B)) : Kˣ) =
      (Additive.toMul (PolygonClass.evaluate L β u) : Kˣ) *
        (Additive.toMul ((β j).evaluate B) : Kˣ) := by
  rw [map_add, toMul_add, PolygonClass.evaluate_disc]

end Junction

end JainFirst.PSS
