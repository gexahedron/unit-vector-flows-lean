module

public import JainFirst.AntidiagonalRelative
public import JainFirst.RelativeArea
import JainFirst.Antidiagonal

/-!
# Relative area of the antidiagonal

The sum of the two round sphere forms vanishes on the antidiagonal. It
therefore defines an area functional on the integral relative classes.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace JainFirst

local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

private theorem contMDiff_antidiagonal :
    ContMDiff (𝓡 2) I₂ ∞ (fun x : UnitSphere => (x, -x)) :=
  isLagrangianEmbedding_antidiagonal.isImmersion.contMDiff

private theorem mpullback_sphereProduct_antidiagonal :
    mpullback (𝓡 2) I₂ (fun x : UnitSphere => (x, -x))
      (sphereAreaForm.prod sphereAreaForm).val = 0 := by
  have h := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
    (hσ := isSymplectic_sphereProduct.isNondegenerate) contMDiff_antidiagonal).mp
    isLagrangianEmbedding_antidiagonal.isLagrangianMap.isIsotropicMap
  simpa only [SmoothForm.coe_mpullback, Submodule.coe_zero] using
    congrArg (fun (form : SmoothForm (𝓡 2) UnitSphere ℝ 2) ↦ form.val) h

/-- The symplectic area on integral relative second homology of the antidiagonal pair. -/
def antidiagonalRelativeArea :
    antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2 ⟶ ModuleCat.of ℤ ℝ :=
  relativeArea contMDiff_antidiagonal (isEmbedding_graph continuous_neg)
    (sphereAreaForm.prod sphereAreaForm)
    ((SmoothForm.isClosed_def _).mp isSymplectic_sphereProduct.isClosed)
    mpullback_sphereProduct_antidiagonal

/-- The area of any antidiagonal class is its integer degree times the area of either
factor sphere. -/
theorem antidiagonalRelativeArea_eq_degree_smul (p : UnitSphere) (j : Bool)
    (a : ↥(antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2)) :
    antidiagonalRelativeArea a = antidiagonalSecondHomologyIso.hom a •
      antidiagonalRelativeArea (antidiagonalSphereFactorClass p j) := by
  let e : ↥(antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2) ≃+ ℤ :=
    antidiagonalSecondHomologyIso.toLinearEquiv.toAddEquiv
  let s := antidiagonalSphereFactorClass p j
  let area := antidiagonalRelativeArea.hom.toAddMonoidHom
  have hs : e s = 1 := antidiagonalSecondHomologyIso_sphereFactor p j
  have h : a = e a • s := e.injective (by rw [map_zsmul, hs, zsmul_eq_mul, Int.cast_id, mul_one])
  change area a = e a • area s
  exact (congrArg area h).trans (map_zsmul area (e a) s)

end JainFirst
