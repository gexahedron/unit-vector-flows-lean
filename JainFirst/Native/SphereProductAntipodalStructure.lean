module

public import JainFirst.Native.SphereStructureMetric
public import JainFirst.Native.SphereAntipodalGeometry
import all JainFirst.Floer.Triangle
import all JainFirst.SphereProductMaslovSections

/-! The simultaneous sphere antipode anticommutes with the actual standard
almost-complex structure on the trine ambient product. -/

@[expose] public noncomputable section

open TauCeti
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The sphere antipode is anti-complex for the standard round-sphere structure. -/
theorem sphereAntipode_antiStructure (p : UnitSphere) (v : TangentSpace (𝓡 2) p) :
    roundSphereStructure (sphereAntipode p)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p v) =
        -mfderiv (𝓡 2) (𝓡 2) sphereAntipode p (roundSphereStructure p v) := by
  apply ext_inner_left ℝ
  intro z
  obtain ⟨w, rfl⟩ := (sphereAntipode.isInvertible_mfderiv (by simp)).surjective z
  rw [inner_neg_right, sphereAntipode_metric,
    ← roundSphereStructure_metric, ← roundSphereStructure_metric,
    roundSphereStructure.apply_apply, roundSphereStructure.apply_apply,
    SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_neg_right,
    sphereAntipode_antiForm, neg_neg]

private theorem triangleCoordinates_mfderiv_round (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) triangleCoordinates p v =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundSphereCoordinates.symm p.1 v.1,
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundSphereCoordinates.symm p.2.1 v.2.1,
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundSphereCoordinates.symm p.2.2 v.2.2) := by
  change mfderiv triangleModel (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)))
    (Prod.map roundSphereCoordinates.symm
      (Prod.map roundSphereCoordinates.symm roundSphereCoordinates.symm)) p v = _
  rw [mfderiv_prodMap (roundSphereCoordinates.symm.mdifferentiable (by simp) _)
    ((roundSphereCoordinates.symm.mdifferentiable (by simp) _).prodMap
      (roundSphereCoordinates.symm.mdifferentiable (by simp) _)),
    mfderiv_prodMap (roundSphereCoordinates.symm.mdifferentiable (by simp) _)
      (roundSphereCoordinates.symm.mdifferentiable (by simp) _)]
  rfl

/-- The actual triangle background structure is the product of the standard sphere
structures in the round coordinates. -/
theorem triangleProductStructure_round_apply (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    triangleProductStructure p v =
      (roundSphereStructure p.1 v.1, roundSphereStructure p.2.1 v.2.1,
        roundSphereStructure p.2.2 v.2.2) := by
  have hs (q : UnitSphere) (w : TangentSpace (𝓡 2) q) :
      Complex.I * (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundSphereCoordinates.symm q w) =
        (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundSphereCoordinates.symm q
          (roundSphereStructure q w)) := by
    have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply roundSphereCoordinates.symm
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) q w
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
    simpa only [smul_eq_mul] using h.symm
  apply (triangleCoordinates.isInvertible_mfderiv (by simp)).injective
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply triangleCoordinates
    (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
      RiemannTrineProduct) p v
  change mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) triangleCoordinates p
    (triangleProductStructure p v) = _ at h
  rw [h, triangleCoordinates_mfderiv_round, triangleCoordinates_mfderiv_round,
    SmoothAlmostComplexStructure.ofComplexManifold_apply]
  exact Prod.ext (by simpa only [Prod.smul_mk, smul_eq_mul] using hs p.1 v.1)
    (Prod.ext (by simpa only [Prod.smul_mk, smul_eq_mul] using hs p.2.1 v.2.1)
      (by simpa only [Prod.smul_mk, smul_eq_mul] using hs p.2.2 v.2.2))

private theorem ambientAntipode_mfderiv_round (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    mfderiv triangleModel triangleModel Pairwise.TrineAmbient.ambientAntipode p v =
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.1 v.1,
        mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.1 v.2.1,
        mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.2 v.2.2) := by
  change mfderiv triangleModel triangleModel
    (Prod.map sphereAntipode (Prod.map sphereAntipode sphereAntipode)) p v = _
  rw [mfderiv_prodMap (sphereAntipode.mdifferentiable (by simp) _)
    ((sphereAntipode.mdifferentiable (by simp) _).prodMap
      (sphereAntipode.mdifferentiable (by simp) _)),
    mfderiv_prodMap (sphereAntipode.mdifferentiable (by simp) _)
      (sphereAntipode.mdifferentiable (by simp) _)]
  rfl

/-- The simultaneous antipode anticommutes with the background structure used for the
triangle disc potential, on the whole ambient product. -/
theorem triangleProductStructure_antipode (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    triangleProductStructure (Pairwise.TrineAmbient.ambientAntipode p)
      (mfderiv triangleModel triangleModel Pairwise.TrineAmbient.ambientAntipode p v) =
        -mfderiv triangleModel triangleModel Pairwise.TrineAmbient.ambientAntipode p
          (triangleProductStructure p v) := by
  rw [triangleProductStructure_round_apply, ambientAntipode_mfderiv_round,
    ambientAntipode_mfderiv_round, triangleProductStructure_round_apply]
  exact Prod.ext (sphereAntipode_antiStructure p.1 v.1)
    (Prod.ext (sphereAntipode_antiStructure p.2.1 v.2.1)
      (sphereAntipode_antiStructure p.2.2 v.2.2))

end JainFirst.Floer
