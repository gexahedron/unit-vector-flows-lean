module

public import JainFirst.Native.BlockC2SphereChern
public import TauCeti.Geometry.Manifold.Degree.Homological
public import JainFirst.J0TriangleSphereArea
import all JainFirst.Native.BlockC2SphereChern
import all JainFirst.J0TriangleSphereArea
import all TauCeti.Geometry.Manifold.Complex.FundamentalClass
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Sphere degree, actual tangent Chern pairing and area normalization

The homological degree formula compares the same complex fundamental class
used by the tangent Euler pairing with integration of the round sphere form.
The factor is `2 * pi` per Chern unit. No holomorphicity or analytic index is
needed for this smooth-sphere comparison.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Module Set TauCeti
open JainFirst.SphereAreaComparison
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- The canonical degree-two singular-homology functor with V2's integral coefficients. -/
abbrev sphereChernHomologyFunctor :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- The canonical complex orientation, indexed by the actual real dimension two. -/
def riemannSphereOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ) (Fin 2) :=
  (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))

/-- The actual tangent Euler pairing in the lifted integral coefficient object used by V2. -/
def liftedRiemannSphereTangentChern :
    sphereChernHomologyFunctor.obj (TopCat.of (OnePoint ℂ)) →ₗ[ℤ] ℤ :=
  liftedSphereTangentChern

/-- Homological degree in the canonical complex orientation, without a freely chosen sign. -/
def riemannSphere_degree (f : C(OnePoint ℂ, OnePoint ℂ)) : ℤ :=
  (complexHomologicalOrientation (OnePoint ℂ)).degree
    (complexHomologicalOrientation (OnePoint ℂ)) Complex.finrank_real_complex f

/-- A smooth sphere map pulls the actual tangent Chern number back with its integral degree. -/
theorem riemannSphere_liftedChern_mapFundamentalClass (f : C(OnePoint ℂ, OnePoint ℂ)) :
    liftedRiemannSphereTangentChern
      ((sphereChernHomologyFunctor.map (TopCat.ofHom f)).hom
        (complexFundamentalClass (OnePoint ℂ))) = 2 * riemannSphere_degree f := by
  have hpush : (sphereChernHomologyFunctor.map (TopCat.ofHom f)).hom
      (complexFundamentalClass (OnePoint ℂ)) =
      riemannSphere_degree f • complexFundamentalClass (OnePoint ℂ) := by
    exact (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass_eq_degree_smul
      (complexHomologicalOrientation (OnePoint ℂ)) Complex.finrank_real_complex
      Complex.finrank_real_complex f
  rw [hpush, map_zsmul]
  change riemannSphere_degree f •
    liftedSphereTangentChern (complexFundamentalClass (OnePoint ℂ)) = _
  rw [lifted_tangentEuler_fundamental, zsmul_eq_mul, Int.cast_id, mul_comm]

/-- The round area of a smooth sphere map is four pi times its canonical integral degree. -/
theorem riemannSphere_integral_eq_four_pi_mul_degree (f : C(OnePoint ℂ, OnePoint ℂ))
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    integralTopForm riemannSphereOrientation
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f
        ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val)) =
      (4 * Real.pi) * (riemannSphere_degree f : ℝ) := by
  have h := Manifold.Orientation.integralTopForm_mpullback_eq_degree_toHomologicalOrientation_mul
    Complex.finrank_real_complex riemannSphereOrientation riemannSphereOrientation hf
    f.continuous.isProperMap (OnePoint.fubiniStudyForm.isSmoothForm.smul (4 * Real.pi))
    (isClosed_tsupport _).isCompact
  have hnorm : integralTopForm riemannSphereOrientation OnePoint.fubiniStudyForm.val = 1 :=
    OnePoint.integralTopForm_fubiniStudyForm
  rw [integralTopForm_smul, hnorm, mul_one] at h
  change integralTopForm riemannSphereOrientation _ =
    (riemannSphere_degree f : ℝ) * (4 * Real.pi) at h
  exact h.trans (mul_comm _ _)

/-- Integration and the actual tangent Chern pairing agree on the same pushed-forward
complex fundamental class. The normalization is two pi per Chern unit. -/
theorem riemannSphere_integral_eq_two_pi_mul_tangentChern (f : C(OnePoint ℂ, OnePoint ℂ))
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    integralTopForm riemannSphereOrientation
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f
        ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val)) =
      (2 * Real.pi) * (liftedRiemannSphereTangentChern
        ((sphereChernHomologyFunctor.map (TopCat.ofHom f)).hom
          (complexFundamentalClass (OnePoint ℂ))) : ℝ) := by
  rw [riemannSphere_integral_eq_four_pi_mul_degree f hf,
    riemannSphere_liftedChern_mapFundamentalClass]
  push_cast
  ring

end JainFirst.Native.Slice.Block
