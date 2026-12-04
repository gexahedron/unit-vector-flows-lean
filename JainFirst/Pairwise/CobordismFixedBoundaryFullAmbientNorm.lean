module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import all JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame

/-! The intrinsic tangent model norm is exactly the norm of the
differential of the maintained planar-times-spheres ambient inclusion. -/

public noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private theorem cobordismFixedBoundary_norm_prodAmbient
    {E E' W W' H H' M M' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace H M] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [I.Boundaryless] [J.Boundaryless]
    [IsManifold I ∞ M] [IsManifold J ∞ M']
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J 𝓘(ℝ, W') ∞ M' W')
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hj : ∀ (x : M') (v : TangentSpace J x),
      ‖mvfderiv J j x v‖ = ‖tangentSpaceCastModel J x v‖)
    (x : M × M') (v : TangentSpace (I.prod J) x) :
    ‖mvfderiv (I.prod J) (cobordismFixedBoundary_prodAmbient i j) x v‖ =
      ‖tangentSpaceCastModel (I.prod J) x v‖ := by
  have he : ⇑(cobordismFixedBoundary_prodAmbient i j) = Prod.map i j :=
    funext (fun z ↦ cobordismFixedBoundary_prodAmbient_apply i j z)
  have hd : mvfderiv (I.prod J) (Prod.map i j) x v =
      (mvfderiv I i x.1 v.1, mvfderiv J j x.2 v.2) := by
    simpa only [mvfderiv_apply_eq_mfderiv_apply] using
      cobordismFixedBoundary_prodDerivative i j x v
  rw [he, hd, Prod.norm_def, hi, hj]; rfl

variable (D : Type) [Fintype D]
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ (sphereProductModel D))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

/-- The round readout measures the maintained original intrinsic norm,
not a replacement norm chosen only on the reference strip. -/
theorem norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion
    (x : Target) (v : TangentSpace Iₘ x) :
    ‖mvfderiv Iₘ (cobordismFixedBoundary_fullAmbientInclusion D) x v‖ =
      ‖tangentSpaceCastModel Iₘ x v‖ := by
  have hs : ∀ (y : UnitSphere) (w : TangentSpace (𝓡 2) y),
      ‖mvfderiv (𝓡 2) cobordismFixedBoundary_sphereInclusion y w‖ =
        ‖tangentSpaceCastModel (𝓡 2) y w‖ := by
    intro y w
    rw [cobordismFixedBoundary_sphereInclusion_coe]
    exact norm_mvfderiv_unitSphere_coe y w
  have hC : ∀ (p : ℂ) (w : TangentSpace 𝓘(ℝ, ℂ) p),
      ‖mvfderiv 𝓘(ℝ, ℂ) (SmoothEmbedding.id (I := 𝓘(ℝ,ℂ)) (n := ∞)) p w‖ =
        ‖tangentSpaceCastModel 𝓘(ℝ, ℂ) p w‖ := by
    intro p w
    rw [SmoothEmbedding.coe_id, mvfderiv_apply_eq_mfderiv_apply, mfderiv_id]; rfl
  have hPair := cobordismFixedBoundary_norm_prodAmbient cobordismFixedBoundary_sphereInclusion
    cobordismFixedBoundary_sphereInclusion hs hs
  have hLeft := cobordismFixedBoundary_norm_prodAmbient (SmoothEmbedding.id (I := 𝓘(ℝ,ℂ)) (n := ∞))
    (cobordismFixedBoundary_prodAmbient cobordismFixedBoundary_sphereInclusion
      cobordismFixedBoundary_sphereInclusion) hC hPair
  have hRight : ∀ (p : D → UnitSphere) (w : TangentSpace (sphereProductModel D) p),
      ‖mvfderiv (sphereProductModel D) (cobordismFixedBoundary_sphereProductInclusion D) p w‖ =
        ‖tangentSpaceCastModel (sphereProductModel D) p w‖ := by
    intro p w
    have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    rw [he]
    exact norm_mvfderiv_sphereProductInclusion D p w
  exact cobordismFixedBoundary_norm_prodAmbient _ _ hLeft hRight x v

end JainFirst.Pairwise
