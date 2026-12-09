module

public import JainFirst.Pairwise.PlaneHandle
public import JainFirst.Pairwise.NativeCircleReduction
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-! Lifting the global reduced annular trace to the native product of two spheres. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.EdgeCircleLift

open SphereCylinder GraphTrace

variable {W : Type*} [TopologicalSpace W] [ChartedSpace Plane W]
  [IsManifold 𝓘(ℝ, Plane) ∞ W]

/-- The nonpolar circle lift preserves the Lagrangian condition for the actual
annulus form. In particular this applies to the single global plane handle,
including its exterior annuli and the periodic longitude seam. -/
theorem nativeSurfaceLift_of_annulus_isLagrangianEmbedding
    {f : W → ℂ × (heightDomain × Circle)}
    (hf : nativeAnnulusForm_isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, Plane) f) :
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding
      (𝓘(ℝ, Plane).prod (𝓡 1)) (nativeSurfaceLift f) := by
  apply nativeSurfaceLift_isLagrangianEmbedding hf.isSmoothEmbedding
  apply (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
    (contMDiff_nativeReducedSurface hf.isSmoothEmbedding.contMDiff)).mpr
  change SmoothForm.mpullback (annulusSphereChart ∘ f)
    (contMDiff_annulusSphereChart.comp hf.isSmoothEmbedding.contMDiff)
    (stdComplexSymplecticForm.constSmooth.prod sphereAreaForm) = 0
  rw [← SmoothForm.mpullback_mpullback f annulusSphereChart
    hf.isSmoothEmbedding.contMDiff contMDiff_annulusSphereChart,
    ← nativeAnnulusForm_eq_sphere_pullback]
  exact (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
    hf.isSmoothEmbedding.contMDiff).mp hf.isLagrangianMap.isIsotropicMap

end JainFirst.Pairwise.EdgeCircleLift
