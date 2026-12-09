module

public import JainFirst.Floer.DiscPotential
public import JainFirst.TrineDiagonalPositivity
public import JainFirst.RelativeMonotonicity
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import all JainFirst.SphereProductMaslovSections

/-!
# The product complex structure at the triangle Lagrangian

The round and complex sphere coordinates describe the same oriented disc class.
This lets the general disc interface use the checked positivity calculation.
-/

public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

/-- The ordered equilateral-triangle Lagrangian in the three round spheres. -/
abbrev triangle : Set TrineProduct := {p | trineMomentCoordinates p = 0}

/-- The real model on the three round spheres. -/
abbrev triangleModel := ModelWithCorners.prod (𝓡 2) ((𝓡 2).prod (𝓡 2))

private def triangleCoordinates :
    TrineProduct ≃ₘ⟮triangleModel, 𝓘(ℝ, TrineComplexCoordinates)⟯ RiemannTrineProduct where
  toEquiv := sphereDiffeomorph₃.symm.toEquiv
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact sphereDiffeomorph₃.symm.contMDiff
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact sphereDiffeomorph₃.contMDiff

private theorem triangleCoordinates_apply (p : TrineProduct) :
    triangleCoordinates p = riemannTrineToRound.symm p := by
  change trineRiemannCoordinates p = _
  rw [trineRiemannCoordinates_apply]
  rfl

/-- The product complex structure in the round coordinates of the triangle. -/
def triangleProductStructure : SmoothAlmostComplexStructure triangleModel TrineProduct :=
  SmoothAlmostComplexStructure.pullback triangleCoordinates
    (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates RiemannTrineProduct)

private theorem eqOn_round (u : Disc triangleModel triangle) (h : u.IsHolomorphic
    triangleProductStructure) :
    ∃ v : TrineHolomorphicDisc, EqOn v.round u closedDisc := by
  let f := triangleCoordinates ∘ u
  have hhol : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TrineComplexCoordinates) f openDisc := by
    intro z hz
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply isPseudoholomorphicAt_ofComplexManifold_iff.mp
    have hu : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ)
        triangleProductStructure u z := by
      refine isPseudoholomorphicAt_iff_mfderiv.mpr
        ⟨(u.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz)
          ball_subset_closedBall)).mdifferentiableAt (by simp), ?_⟩
      intro w
      change mfderiv 𝓘(ℝ, ℂ) triangleModel u z
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z w) = _
      have hI : (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) z w =
          Complex.I * (show ℂ from w) := by
        simpa only [smul_eq_mul] using
          (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) z w)
      refine (congrArg (mfderiv 𝓘(ℝ, ℂ) triangleModel u z) hI).trans ?_
      rw [mul_comm Complex.I (show ℂ from w)]
      exact (mfderiv 𝓘(ℝ, ℂ) triangleModel u z).toLinearMap.apply_mul_I_eq_of_apply_I_eq
        (A := (triangleProductStructure.toEndomorphism (u z)).toLinearMap)
        (h z hz) (triangleProductStructure.apply_apply (u z)) w
    have hc : IsPseudoholomorphicAt triangleProductStructure
        (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates RiemannTrineProduct)
        triangleCoordinates (u z) :=
      isPseudoholomorphicAt_iff_mfderiv.2 ⟨triangleCoordinates.mdifferentiable (by simp) _,
        SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _⟩
    exact hc.comp hu
  let v : TrineHolomorphicDisc :=
    ⟨f, triangleCoordinates.continuous.comp_continuousOn u.smooth.continuousOn,
      by simpa only [modelWithCornersSelf_prod] using hhol, fun z hz ↦ by
        change trineMomentCoordinates (riemannTrineToRound (triangleCoordinates (u z))) = 0
        rw [triangleCoordinates_apply, Homeomorph.apply_symm_apply]
        exact u.boundary hz⟩
  refine ⟨v, fun z _ ↦ ?_⟩
  change riemannTrineToRound (triangleCoordinates (u z)) = u z
  rw [triangleCoordinates_apply, Homeomorph.apply_symm_apply]

/-- Lemma 4.1 in the manuscript. In the product complex structure the Maslov-two support
consists of the three positive diagonal classes. -/
theorem triangle_product_maslovTwo_support
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hμ : trineRelativeMaslov u.val.relClass = 2) :
    ∃ i : Fin 3, u.val.relClass = trineDiagonalBasis i := by
  obtain ⟨v, hv⟩ := eqOn_round u.val u.property
  have hp : v.pairMap = u.val.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext (fun z ↦ hv (TrineHolomorphicDisc.diskComplexParameter_mem z))
  have hB : v.relClass = u.val.relClass := by
    rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass, complexOrientedDiskClass_eq_neg_standard,
      map_neg]
    rfl
  have hsum : ∑ i, trineIntersection v.relClass i = 1 := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
    rw [← trineRelativeMaslov_eq_intersection_sum]
    exact (congrArg (fun B ↦ (trineRelativeMaslov B : ℤ)) hB).trans hμ
  obtain ⟨i, hi⟩ := v.exists_relClass_eq_trineDiagonalBasis hsum
  exact ⟨i, hB.symm.trans hi⟩

end JainFirst.Floer
