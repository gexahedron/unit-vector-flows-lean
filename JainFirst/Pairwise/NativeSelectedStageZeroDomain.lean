module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Coefficient-domain membership on the entire retained tube radius

The actual finite ambient vertical derivative is the sphere-product
inclusion derivative composed with the inverse of the retained tube frame.
Both factors are injective throughout the original tube ball. Its actual
ambient value is a sphere-product inclusion value. Consequently every
original physical feature and every displacement in that same retained ball
belong to the coefficient domain, without shrinking or replacing the tube.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.SelectedStageZero

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

/-- Every displacement in the full original retained tube ball has an
injective actual ambient vertical derivative and a genuine sphere-product
ambient value. No smaller coefficient ball is selected. -/
theorem full_coefficientDomain
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G A stage} (u : Strip A input output)
    (T : StripProductTransport
      (MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) axes))
    {δ : ℝ}
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T)
    (w : ℝ × ℝ) (x : Dart E → EuclideanSpace ℝ (Fin 2)) (hx : x ∈ ball 0 S.radius) :
    (mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T w, x) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes
        (MixedStageCompatibleCoreMap.ofStrip G u) := by
  change Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u))
      (mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T w, x)) ∧
    mixedStageCompatibleCoreSpatialAmbient G φ axes (MixedStageCompatibleCoreMap.ofStrip G u)
      (mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T w, x) ∈
        sphereProductAmbientOpen (Dart E)
  refine ⟨?_, ?_⟩
  · let L : (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Vec3) :=
      mfderiv (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → Vec3)
        (sphereProductInclusion (Dart E)) (S.tube (w, x))
    have hnorm (v : Dart E → EuclideanSpace ℝ (Fin 2)) : ‖L v‖ = ‖v‖ :=
      norm_mvfderiv_sphereProductInclusion (Dart E) (S.tube (w, x)) v
    have hι : Injective L := (AddMonoidHomClass.isometry_of_norm L hnorm).injective
    intro v z hvz
    apply (S.tube_frame w x hx).symm.injective
    apply hι
    exact (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T S hTube w x hx v).symm.trans
      (hvz.trans (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes
        (MixedStageCompatibleCoreMap.ofStrip G u) T S hTube w x hx z))
  · rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) T S hTube w x]
    exact sphereProductInclusion_mem_ambientOpen (Dart E) _

end JainFirst.Pairwise.SelectedStageZero
