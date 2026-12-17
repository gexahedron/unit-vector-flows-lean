module

public import JainFirst.Floer.Triangle
public import JainFirst.RiemannSphereRoundTangent
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import all JainFirst.SphereProductMaslovSections
import all JainFirst.RiemannSphereRoundTangent

/-! The standard complex structure transported to the round sphere induces the
actual round tangent metric from the outward area form. -/

@[expose] public noncomputable section

open TauCeti
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The smooth stereographic coordinates used for the round sphere structures. -/
def roundSphereCoordinates : OnePoint ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ UnitSphere where
  toEquiv := roundRiemannSphere.toEquiv
  contMDiff_toFun := roundRiemannSphere.contMDiff.of_le (by simp)
  contMDiff_invFun := roundRiemannSphere.symm.contMDiff.of_le (by simp)

/-- The standard sphere structure in the same round coordinates as the triangle
product structure. -/
abbrev roundSphereStructure : SmoothAlmostComplexStructure (𝓡 2) UnitSphere :=
  SmoothAlmostComplexStructure.pullback roundSphereCoordinates.symm
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))

/-- Stereographic transport intertwines the standard complex structures. -/
theorem roundSphereStructure_mfderiv (x : OnePoint ℂ) (v : ℂ) :
    roundSphereStructure (roundSphereCoordinates x)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundSphereCoordinates x v) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundSphereCoordinates x (Complex.I * v) := by
  apply (roundSphereCoordinates.symm.isInvertible_mfderiv (by simp)).injective
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply roundSphereCoordinates.symm
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    (roundSphereCoordinates x) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundSphereCoordinates x v)
  change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) roundSphereCoordinates.symm (roundSphereCoordinates x)
    (roundSphereStructure (roundSphereCoordinates x)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundSphereCoordinates x v)) = _ at h
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
    roundSphereCoordinates.mfderiv_symm_apply_mfderiv_apply (by simp)] at h
  rw [roundSphereCoordinates.mfderiv_symm_apply_mfderiv_apply (by simp)]
  simpa only [smul_eq_mul] using h

/-- The area form and the transported standard complex structure give the round
metric, including at the point at infinity. -/
theorem roundSphereStructure_metric (p : UnitSphere)
    (v w : TangentSpace (𝓡 2) p) :
    sphereAreaForm.eval₂ p v (roundSphereStructure p w) = ⟪v, w⟫_ℝ := by
  obtain ⟨x, rfl⟩ := roundSphereCoordinates.surjective p
  obtain ⟨a, rfl⟩ := (roundSphereCoordinates.isInvertible_mfderiv (by simp)).surjective v
  obtain ⟨b, rfl⟩ := (roundSphereCoordinates.isInvertible_mfderiv (by simp)).surjective w
  change sphereAreaForm.eval₂ (roundSphereCoordinates x)
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundSphereCoordinates x a)
    (roundSphereStructure (roundSphereCoordinates x)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundSphereCoordinates x b)) = _
  rw [roundSphereStructure_mfderiv]
  have hp : SmoothForm.mpullback roundSphereCoordinates roundSphereCoordinates.contMDiff sphereAreaForm =
      (4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    exact mpullback_roundRiemannSphere_sphereAreaForm
  have hf := congrArg (fun f : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
    f.eval₂ x a (Complex.I * (show ℂ from b))) hp
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_smul, smul_eq_mul] at hf
  exact hf.trans (OnePoint.inner_mfderiv_diffeomorphSphere
    roundSphereNorth roundEquatorialIsometry x a b).symm

end JainFirst.Floer
