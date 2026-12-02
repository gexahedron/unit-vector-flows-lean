module

public import JainFirst.Native.BlockLowerComplexTangentRotation
public import JainFirst.Native.BlockLowerHemisphereCoordinates
public import JainFirst.EquatorTorusDeterminantMaslov
import all JainFirst.Floer.V4.PairExistence.SphereProductComplexRotation
import all JainFirst.Native.BlockLowerHemisphereCoordinates
import all JainFirst.Native.BlockTangentDeterminantSections
import all JainFirst.EquatorTorusTangentCharts
import all JainFirst.EquatorTorusHemisphereFrame

/-!
# The exact lower Maslov restriction from six actual disks

Each product hemisphere has an explicit extending complex frame. Pushing that
frame through the literal round rotation gives an extending frame in the native
common tangent core. The two actual tangent-plane identities then give Maslov
index two on all six hemispheres, which determine every integral relative class.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "D₂" => maslovDiskPair
local notation "F" => (Fin 3 → ℂ)

/-- The actual native hemisphere map is the forward rotation of the original
product hemisphere map. -/
theorem blockLowerHemisphereMap_fst_rotation (t : ℝ) (v : Fin 3 × Bool) (z : (D₂).fst) :
    TopPair.Hom.fst (blockLowerHemisphereMap t v) z =
      sphereProductRotationCoordinates (Torus.vertexRotations t)
        (TopPair.Hom.fst (equatorTorusHemisphereMap v) z) := by
  rw [blockLowerHemisphereMap, TopPair.Hom.fst_comp, TopCat.comp_app,
    blockLowerRoundPair_fst]
  rfl

/-- The original hemisphere frame pushed through the actual complex tangent
map of the prescribed round rotations. -/
def lowerHemisphereComplexFrame (t : ℝ) (v : Fin 3 × Bool) (z : (D₂).fst) : F ≃L[ℂ] F :=
  (equatorTorusHemisphereFrame v z).trans
    (sphereProductRotationTangent (Torus.vertexRotations t)
      (TopPair.Hom.fst (equatorTorusHemisphereMap v) z))

/-- These extending frames are continuous in the actual common native
complex tangent bundle, including the closed disk boundary. -/
theorem continuous_lowerHemisphereComplexFrame (t : ℝ) (v : Fin 3 × Bool) :
    Continuous (fun q : (D₂).fst × F ↦
      (⟨TopPair.Hom.fst (blockLowerHemisphereMap t v) q.1,
        lowerHemisphereComplexFrame t v q.1 q.2⟩ : blockComplexTangentCore.TotalSpace)) := by
  have h := continuous_sphereProductRotationTangent_frame (Torus.vertexRotations t)
    (TopPair.Hom.fst (equatorTorusHemisphereMap v)).hom (equatorTorusHemisphereFrame v)
    (continuous_equatorTorusHemisphereFrame v)
  refine h.congr fun q ↦ ?_
  exact congrArg (fun p : Fin 3 → UnitSphere ↦
    (⟨p, lowerHemisphereComplexFrame t v q.1 q.2⟩ : blockComplexTangentCore.TotalSpace))
      (blockLowerHemisphereMap_fst_rotation t v q.1).symm

/-- In each explicit extending frame, the loop of actual lower tangent planes
is the single-coordinate equator tangent loop. -/
theorem lowerHemisphereComplexFrame_maps_tangent (t : ℝ) (v : Fin 3 × Bool) (a : I) :
    let z := (D₂).map (maslovDiskBoundaryPoint a)
    (Submodule.pi univ (fun j ↦ equatorTangentLine
      (if j = v.1 then Circle.expLoop a else 1))).map
        (((lowerHemisphereComplexFrame t v z).toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ) =
      lowerComplexTangentPlane t
        (TopPair.Hom.snd (blockLowerHemisphereMap t v) (maslovDiskBoundaryPoint a)) := by
  let z := (D₂).map (maslovDiskBoundaryPoint a)
  let p := TopPair.Hom.snd (blockLowerHemisphereMap t v) (maslovDiskBoundaryPoint a)
  let w := lowerSupportDiffeomorph t p
  have hinj : Function.Injective (sphereProductRotationCoordinates (Torus.vertexRotations t)) :=
    (productRotation (Torus.vertexRotations t)).injective.comp
      (potentialSphereCoordinates (Fin 3)).symm.injective
  have hw : equatorTorusInclusion 3 w = TopPair.Hom.fst (equatorTorusHemisphereMap v) z := by
    apply hinj
    rw [sphereProductRotationCoordinates_equator, lowerSupportDiffeomorph_val]
    exact (TopPair.Hom.w_apply (blockLowerHemisphereMap t v) (maslovDiskBoundaryPoint a)).trans
      (blockLowerHemisphereMap_fst_rotation t v z)
  have hlocal := equatorTorusTangentPlane_hemisphereFrame v a w hw
  have hrotation := lowerComplexTangentPlane_eq_map_equator_range t p
  change (equatorTorusTangentPlane w).map
    ((sphereProductRotationTangent (Torus.vertexRotations t)
      (equatorTorusInclusion 3 w)).toLinearMap.restrictScalars ℝ) =
        lowerComplexTangentPlane t p at hrotation
  rw [hw] at hrotation
  change (Submodule.pi univ (fun j ↦ equatorTangentLine
    (if j = v.1 then Circle.expLoop a else 1))).map
      (((sphereProductRotationTangent (Torus.vertexRotations t)
        (TopPair.Hom.fst (equatorTorusHemisphereMap v) z)).toLinearMap.restrictScalars ℝ).comp
          ((equatorTorusHemisphereFrame v z).toLinearMap.restrictScalars ℝ)) = _
  rw [Submodule.map_comp, hlocal]
  exact hrotation

/-- The actual native lower determinant section is exactly the existing
lower Maslov homomorphism on every integral relative class. -/
theorem lowerTangentDeterminantSection_winding_eq_maslov (t : ℝ)
    (B : DiscClass (vertexTorus t)) :
    complexLineSectionWinding (lowerTangentDeterminantSection t) B =
      Native.BlockG.lowerMaslov t B :=
  complexLineSectionWinding_lower_eq_maslov_of_hemispherePlanes t blockComplexTangentCore
    (lowerTangentDeterminantSection t) (lowerTangentDeterminantSection_proj t)
    (lowerComplexTangentPlane t) (lowerComplexTangentPlane_isComplexRealForm t)
    (sphereProductComplexRealReference_isComplexRealForm (Fin 3))
    (lowerTangentDeterminantSection_ray t) (lowerHemisphereComplexFrame t)
    (continuous_lowerHemisphereComplexFrame t) (lowerHemisphereComplexFrame_maps_tangent t) B

end JainFirst.Native.Slice.Block
