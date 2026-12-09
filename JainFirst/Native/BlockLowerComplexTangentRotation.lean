module

public import JainFirst.Native.BlockTangentDeterminantSections
public import JainFirst.Floer.V4.PairExistence.SphereProductComplexRotation
public import JainFirst.EquatorTorusHomology
public import JainFirst.Native.SliceTorusBubbles
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
import all JainFirst.Floer.V4.PairExistence.SphereProductComplexRotation
import all JainFirst.Native.BlockTangentDeterminantSections
import all JainFirst.Native.BlockC2AreaAtlas
import all JainFirst.Native.BlockFTangents
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.EquatorRelativeArea

/-!
# The actual lower tangent map under the round rotations

The product-circle inclusion followed by the literal projective rotations is
the fixed complex-coordinate expression of the actual lower parametrization.
Differentiating this square identifies the product-circle tangent range with
the native lower tangent plane in the common complex tangent core.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The round circle-product parametrization has exactly the usual complex
unit-circle coordinates. -/
theorem equatorTorusInclusion_eq_roundCoordinates :
    (equatorTorusInclusion 3 : (Fin 3 → Circle) → (Fin 3 → OnePoint ℂ)) =
      potentialSphereCoordinates (Fin 3) ∘ torusBraneParam := by
  funext w i
  rw [Function.comp_apply, potentialSphereCoordinates_apply]
  change ((w i : ℂ) : OnePoint ℂ) =
    OnePoint.homeomorphSphere.symm (OnePoint.homeomorphSphere ((w i : ℂ) : OnePoint ℂ))
  exact (OnePoint.homeomorphSphere.symm_apply_apply _).symm

/-- Forward complex coordinates and the actual lower parametrization commute. -/
theorem sphereProductRotationCoordinates_equator (t : ℝ) (w : Fin 3 → Circle) :
    sphereProductRotationCoordinates (Torus.vertexRotations t) (equatorTorusInclusion 3 w) =
      lowerParam t w := by
  have hw := congrFun equatorTorusInclusion_eq_roundCoordinates w
  change productRotation (Torus.vertexRotations t)
    ((potentialSphereCoordinates (Fin 3)).symm (equatorTorusInclusion 3 w)) =
      productRotation (Torus.vertexRotations t) (torusBraneParam w)
  rw [hw, Function.comp_apply, Diffeomorph.symm_apply_apply]

/-- The literal complex rotation represents the lower parametrization in the
fixed native complex atlas. -/
theorem complexSphereProductRotation_lowerParam (t : ℝ) (w : Fin 3 → Circle) :
    complexSphereProductRotation (Torus.vertexRotations t) (equatorTorusInclusion 3 w) =
      potentialSphereCoordinates (Fin 3) (lowerParam t w) := by
  rw [← sphereProductRotationCoordinates_coordinates, sphereProductRotationCoordinates_equator]

/-- The actual complex derivative of the rotation is its real derivative. -/
theorem sphereProductRotationTangent_real_apply (t : ℝ)
    (p : Fin 3 → OnePoint ℂ) (x : Fin 3 → ℂ) :
    sphereProductRotationTangent (Torus.vertexRotations t) p x =
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
        (complexSphereProductRotation (Torus.vertexRotations t)) p x : Fin 3 → ℂ) := by
  rw [sphereProductRotationTangent_apply]
  exact (DFunLike.congr_fun
    (((complexSphereProductRotation (Torus.vertexRotations t)).mdifferentiable
      (by simp) _).mfderiv_restrictScalars ℝ) x).symm

/-- The actual complex rotation sends the product-circle tangent range to
the genuine native lower-support tangent plane. -/
theorem lowerComplexTangentPlane_eq_map_equator_range
    (t : ℝ) (p : vertexTorus t) :
    (mfderiv LowerModel 𝓘(ℝ, Fin 3 → ℂ) (equatorTorusInclusion 3)
      (lowerSupportDiffeomorph t p) :
        TangentSpace LowerModel (lowerSupportDiffeomorph t p) →L[ℝ] (Fin 3 → ℂ)).range.map
      ((sphereProductRotationTangent (Torus.vertexRotations t)
        (equatorTorusInclusion 3 (lowerSupportDiffeomorph t p))).toLinearMap.restrictScalars ℝ) =
          lowerComplexTangentPlane t p := by
  let := lowerSupportCharts t
  let := lowerSupport_isManifold t
  let r := complexSphereProductRotation (Torus.vertexRotations t)
  have hι : MDifferentiable LowerModel 𝓘(ℝ, Fin 3 → ℂ) (equatorTorusInclusion 3) := by
    rw [equatorTorusInclusion_eq_roundCoordinates]
    exact ((potentialSphereCoordinates (Fin 3)).contMDiff.comp
      contMDiff_torusBraneParam).mdifferentiable (by simp)
  have hr : MDifferentiable 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) r :=
    fun q ↦ (r.mdifferentiable (by simp) q).restrictScalars ℝ
  have hfactor :
      (r ∘ equatorTorusInclusion 3) ∘ lowerSupportDiffeomorph t =
        (fun q : vertexTorus t ↦ potentialSphereCoordinates (Fin 3) q.val) := by
    funext q
    change r (equatorTorusInclusion 3 (lowerSupportDiffeomorph t q)) = _
    rw [complexSphereProductRotation_lowerParam, lowerSupportDiffeomorph_val]
  have ht : lowerComplexTangentPlane t p =
      (mfderiv LowerModel 𝓘(ℝ, Fin 3 → ℂ) (r ∘ equatorTorusInclusion 3)
        (lowerSupportDiffeomorph t p) :
          TangentSpace LowerModel (lowerSupportDiffeomorph t p) →L[ℝ] (Fin 3 → ℂ)).range := by
    have h := range_mfderiv_comp_model (hr.comp hι) (lowerSupportDiffeomorph t) p
    rw [hfactor] at h
    exact h
  have hcomp : (mfderiv LowerModel 𝓘(ℝ, Fin 3 → ℂ) (r ∘ equatorTorusInclusion 3)
      (lowerSupportDiffeomorph t p) :
        TangentSpace LowerModel (lowerSupportDiffeomorph t p) →L[ℝ] (Fin 3 → ℂ)) =
      ((sphereProductRotationTangent (Torus.vertexRotations t)
        (equatorTorusInclusion 3 (lowerSupportDiffeomorph t p))).toContinuousLinearMap.restrictScalars ℝ).comp
          (mfderiv LowerModel 𝓘(ℝ, Fin 3 → ℂ) (equatorTorusInclusion 3)
            (lowerSupportDiffeomorph t p)) := by
    calc
      _ = (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) r
          (equatorTorusInclusion 3 (lowerSupportDiffeomorph t p))).comp
          (mfderiv LowerModel 𝓘(ℝ, Fin 3 → ℂ) (equatorTorusInclusion 3)
            (lowerSupportDiffeomorph t p)) :=
        mfderiv_comp _ (hr _) (hι _)
      _ = _ := by
        apply ContinuousLinearMap.ext
        intro x
        exact (sphereProductRotationTangent_real_apply t _ _).symm
  rw [ht, hcomp]
  exact (LinearMap.range_comp _ _).symm

end JainFirst.Native.Slice.Block
