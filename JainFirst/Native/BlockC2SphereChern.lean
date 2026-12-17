module

public import JainFirst.Native.BlockC2EulerComplex
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import JainFirst.TrineSphereHomology
import all TauCeti.Geometry.Manifold.Complex.FundamentalClass
import all TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import all Mathlib.Algebra.Module.ULift

/-!
# Actual tangent Euler pairings of the sphere factors

The first Chern pairing used in V2 is the complex Euler class of the actual
Riemann-sphere tangent line. Its value on the complex fundamental class is two.
Its value on every integral class is even, and two is attained. These statements
use the actual Euler class rather than a freely assigned integer index.

The Euler class has `ULift ℤ` chain coefficients. The native relative homology
uses `ℤ`; the canonical `uliftIntHomologyIso` is retained explicitly when passing
between them. Identifying this Chern pairing with the strip Fredholm index is
not part of these facts.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private abbrev LiftedSphereH2 :=
  ((TopCat.toSSet.obj (TopCat.of (OnePoint ℂ))).homology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 : ModuleCat ℤ)

private def liftedSphereTangentChern : LiftedSphereH2 →ₗ[ℤ] ℤ :=
  (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toLinearMap.comp
    ((TopCat.of (OnePoint ℂ)).singularKronecker
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ 2
      (complexEulerClass ℂ (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type)
        (r := 0) (finrank_self ℂ))).hom

/-- The actual complex-tangent Euler pairing, with the native integral coefficients. -/
def riemannSphereTangentChern : IntegralSecondHomology (OnePoint ℂ) →ₗ[ℤ] ℤ :=
  liftedSphereTangentChern.comp
    (uliftIntHomologyIso (TopCat.of (OnePoint ℂ)) 2).inv.hom

/-- The actual complex-tangent Euler class pairs to two with the complex orientation. -/
theorem riemannSphere_tangentEuler_number :
    ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass
      Complex.finrank_real_complex (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id (OnePoint ℂ))
      (complexEulerClass ℂ (TangentSpace 𝓘(ℂ, ℂ) : OnePoint ℂ → Type)
        (r := 0) (finrank_self ℂ))).down = 2 := by
  rw [evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar,
    eulerChar_onePoint, Complex.finrank_real_complex]
  norm_num

private theorem lifted_tangentEuler_fundamental :
    liftedSphereTangentChern (complexFundamentalClass (OnePoint ℂ)) = 2 := by
  have h := riemannSphere_tangentEuler_number
  rw [HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.mapFundamentalClass_id] at h
  exact h

private theorem lifted_tangentChern_even (C : LiftedSphereH2) :
    Even (liftedSphereTangentChern C) := by
  obtain ⟨d, hd⟩ := (complexHomologicalOrientation (OnePoint ℂ)).exists_eq_zsmul_fundamentalClass
    Complex.finrank_real_complex C
  rw [hd, map_zsmul]
  rw [← complexFundamentalClass_def, lifted_tangentEuler_fundamental, zsmul_eq_mul]
  exact ⟨d, by simp only [Int.cast_id]; ring⟩

/-- Every integral sphere class has even actual tangent Chern number. -/
theorem riemannSphere_tangentChern_even (B : IntegralSecondHomology (OnePoint ℂ)) :
    Even (riemannSphereTangentChern B) :=
  lifted_tangentChern_even _

/-- Two is attained by the actual tangent Chern pairing on native integral homology. -/
theorem riemannSphere_tangentChern_two :
    ∃ B : IntegralSecondHomology (OnePoint ℂ), riemannSphereTangentChern B = 2 := by
  refine ⟨(uliftIntHomologyIso (TopCat.of (OnePoint ℂ)) 2).hom.hom
    (complexFundamentalClass (OnePoint ℂ)), ?_⟩
  change liftedSphereTangentChern
    ((uliftIntHomologyIso (TopCat.of (OnePoint ℂ)) 2).inv.hom
      ((uliftIntHomologyIso (TopCat.of (OnePoint ℂ)) 2).hom.hom
        (complexFundamentalClass (OnePoint ℂ)))) = 2
  rw [show (uliftIntHomologyIso (TopCat.of (OnePoint ℂ)) 2).inv.hom
      ((uliftIntHomologyIso (TopCat.of (OnePoint ℂ)) 2).hom.hom
        (complexFundamentalClass (OnePoint ℂ))) = complexFundamentalClass (OnePoint ℂ) from
    (uliftIntHomologyIso (TopCat.of (OnePoint ℂ)) 2).hom_inv_id_apply _]
  exact lifted_tangentEuler_fundamental

end JainFirst.Native.Slice.Block
