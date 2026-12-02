module

public import JainFirst.Native.BlockTangentDeterminantSections
public import JainFirst.Floer.V4.PairExistence.SphereProductComplexRegrouping
public import JainFirst.Native.BlockGDiscCoordinates
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
import all JainFirst.Floer.V4.PairExistence.SphereProductComplexRegrouping
import all JainFirst.Native.BlockTangentDeterminantSections
import all JainFirst.Native.BlockC2AreaAtlas
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.BlockFTangents
import all JainFirst.SphereProductMaslovSections

/-!
# The actual upper tangent map under coordinate regrouping

The support diffeomorphism and the ambient holomorphic regrouping commute as
maps of the actual sphere points. Differentiating this identity identifies the
native upper tangent plane with the existing trine tangent plane.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The continuous sphere regrouping is the exact native triangle coordinate
map used to transport integral relative classes. -/
theorem sphereTripleRegrouping_eq_triangleCoordinates (p : Fin 3 → UnitSphere) :
    sphereTripleRegrouping p = Native.BlockG.triangleCoordinates p := by
  unfold sphereTripleRegrouping Native.BlockG.triangleCoordinates
  rfl

/-- The support diffeomorphism is the restriction of that same ambient map. -/
theorem upperSupportDiffeomorph_regrouping
    (p : (trine : Set (Fin 3 → UnitSphere))) :
    (upperSupportDiffeomorph p).val = sphereTripleRegrouping p.val := by
  calc
    _ = sphereTripleRegrouping (upperParam (upperSupportDiffeomorph p)) := rfl
    _ = _ := congrArg sphereTripleRegrouping (upperSupportDiffeomorph_val p)

/-- The complex differential of regrouping is its real differential after
restriction of scalars. -/
theorem complexTangentTripleRegrouping_real_apply
    (p : Fin 3 → UnitSphere) (x : Fin 3 → ℂ) :
    complexTangentTripleRegrouping p x =
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, TrineComplexCoordinates)
        complexTripleRegrouping (potentialSphereCoordinates (Fin 3) p) x :
          TrineComplexCoordinates) := by
  rw [complexTangentTripleRegrouping_apply]
  exact (DFunLike.congr_fun
    ((complexTripleRegrouping.mdifferentiable (by simp) _).mfderiv_restrictScalars ℝ) x).symm

/-- The original upper tangent image maps to the literal existing trine tangent
image, not merely to a chosen phase representative. -/
theorem upperComplexTangentPlane_map_regrouping
    (p : (trine : Set (Fin 3 → UnitSphere))) :
    (upperComplexTangentPlane p).map
      ((complexTangentTripleRegrouping p.val).toLinearMap.restrictScalars ℝ) =
        trineRiemannTangentPlane (upperSupportDiffeomorph p) := by
  let := upperSupportCharts
  let := upperSupport_isManifold
  let k : ↥(trine : Set (Fin 3 → UnitSphere)) → (Fin 3 → OnePoint ℂ) :=
    fun q ↦ potentialSphereCoordinates (Fin 3) q.val
  let f : TrineLevel → RiemannTrineProduct := fun q ↦ trineRiemannCoordinates q.val
  have hk : MDifferentiable UpperModel 𝓘(ℝ, Fin 3 → ℂ) k :=
    ((potentialSphereCoordinates (Fin 3)).contMDiff.comp
      upperSupport_lagrangian.isImmersion.contMDiff).mdifferentiable (by simp)
  have hf : MDifferentiable UpperModel 𝓘(ℝ, TrineComplexCoordinates) f :=
    contMDiff_trineRiemannEmbedding.mdifferentiable (by simp)
  have hfactor : f ∘ upperSupportDiffeomorph = complexTripleRegrouping ∘ k := by
    funext q
    change trineRiemannCoordinates (upperSupportDiffeomorph q).val = _
    rw [upperSupportDiffeomorph_regrouping]
    exact sphereTripleRegrouping_coordinates q.val
  have ht : trineRiemannTangentPlane (upperSupportDiffeomorph p) =
      (mfderiv UpperModel 𝓘(ℝ, TrineComplexCoordinates)
        (complexTripleRegrouping ∘ k) p :
          TangentSpace UpperModel p →L[ℝ] TrineComplexCoordinates).range := by
    calc
      _ = (mfderiv UpperModel 𝓘(ℝ, TrineComplexCoordinates)
          (f ∘ upperSupportDiffeomorph) p).range :=
        (range_mfderiv_comp_model hf upperSupportDiffeomorph p).symm
      _ = _ := by rw [hfactor]
  have hcomp : (mfderiv UpperModel 𝓘(ℝ, TrineComplexCoordinates)
      (complexTripleRegrouping ∘ k) p :
        TangentSpace UpperModel p →L[ℝ] TrineComplexCoordinates) =
      ((complexTangentTripleRegrouping p.val).toContinuousLinearMap.restrictScalars ℝ).comp
        (mfderiv UpperModel 𝓘(ℝ, Fin 3 → ℂ) k p) := by
    calc
      _ = (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, TrineComplexCoordinates)
          complexTripleRegrouping (k p)).comp
          (mfderiv UpperModel 𝓘(ℝ, Fin 3 → ℂ) k p) :=
        mfderiv_comp p ((complexTripleRegrouping.mdifferentiable (by simp) _).restrictScalars ℝ)
          (hk p)
      _ = _ := by
        apply ContinuousLinearMap.ext
        intro x
        exact (complexTangentTripleRegrouping_real_apply p.val _).symm
  rw [ht, hcomp]
  exact (LinearMap.range_comp _ _).symm

end JainFirst.Native.Slice.Block
