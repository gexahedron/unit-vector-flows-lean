module

public import JainFirst.TriangleFactorSymmetry
import all JainFirst.Floer.Triangle
import all JainFirst.SphereProductMaslovSections

/-!
# The cyclic factor permutation is holomorphic

In Riemann-sphere coordinates the cyclic factor permutation is the holomorphic permutation
of the three factors. Its real differential therefore commutes with multiplication by `i`.
Hence the product complex structure of the triangle, `triangleProductStructure`, is invariant
under pullback along `triangleRotate`. In particular `σ^* J` is close to `J₀` whenever `J` is,
so the neighbourhood of `J₀` used for the Maslov-two support is stable under `σ`.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

local notation "V₃" => TrineComplexCoordinates

private def riemannRotate :
    RiemannTrineProduct ≃ₘ⟮𝓘(ℝ, V₃), 𝓘(ℝ, V₃)⟯ RiemannTrineProduct where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact contMDiff_snd.snd.prodMk (contMDiff_fst.prodMk contMDiff_snd.fst)
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    exact contMDiff_snd.fst.prodMk (contMDiff_snd.snd.prodMk contMDiff_fst)

private theorem mdifferentiable_riemannRotate :
    MDifferentiable 𝓘(ℂ, V₃) 𝓘(ℂ, V₃)
      (fun p : RiemannTrineProduct ↦ ((p.2.2, p.1, p.2.1) : RiemannTrineProduct)) := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  exact mdifferentiable_snd.snd.prodMk (mdifferentiable_fst.prodMk mdifferentiable_snd.fst)

private theorem pullback_riemannRotate :
    SmoothAlmostComplexStructure.pullback riemannRotate
        (SmoothAlmostComplexStructure.ofComplexManifold V₃ RiemannTrineProduct) =
      SmoothAlmostComplexStructure.ofComplexManifold V₃ RiemannTrineProduct := by
  symm
  rw [SmoothAlmostComplexStructure.eq_pullback_iff]
  intro x v
  exact (isPseudoholomorphicAt_iff_mfderiv.mp
    (isPseudoholomorphicAt_ofComplexManifold_iff.mpr (mdifferentiable_riemannRotate x))).2 v

private theorem triangleRotate_trans_coordinates :
    triangleRotate.trans triangleCoordinates = triangleCoordinates.trans riemannRotate := by
  apply Diffeomorph.ext
  intro p
  change trineRiemannCoordinates (triangleRotate p) = riemannRotate (trineRiemannCoordinates p)
  rw [trineRiemannCoordinates_apply, trineRiemannCoordinates_apply]
  rfl

/-- The product complex structure is invariant under the cyclic factor permutation. -/
theorem pullback_triangleRotate_triangleProductStructure :
    SmoothAlmostComplexStructure.pullback triangleRotate triangleProductStructure =
      triangleProductStructure := by
  rw [triangleProductStructure, ← SmoothAlmostComplexStructure.pullback_trans,
    triangleRotate_trans_coordinates, SmoothAlmostComplexStructure.pullback_trans,
    pullback_riemannRotate]

/-- The cyclic factor permutation is pseudoholomorphic for the product structure. -/
theorem mfderiv_triangleRotate_triangleProductStructure (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    mfderiv triangleModel triangleModel triangleRotate p (triangleProductStructure p v) =
      triangleProductStructure (triangleRotate p)
        (mfderiv triangleModel triangleModel triangleRotate p v) := by
  conv_lhs => rw [← pullback_triangleRotate_triangleProductStructure]
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _

end JainFirst.Floer
