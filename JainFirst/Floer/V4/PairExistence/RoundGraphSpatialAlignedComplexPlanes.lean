module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCommonComplexFrames
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCommonComplexFrames

/-!
# Boundary planes in the aligned original strip frame

The axial comparison in the first boundary plane cancels its inverse in
the extending ambient frame. The identity is valid for every real plane
and does not require an orientation or a choice of basis.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open Floer StripProductTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H]
  (e : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] H)
  (he : ∀ x, e (StripProductTransport.modelStructure
    (u := heightGraphStripStraightenedMap G X Y φ u) x) = Complex.I • e x)
  (a : H ≃L[ℂ] (Dart E → ℂ))
  (C : (ChordInterval × ChordInterval) → H ≃L[ℂ] H)

/-- The actual axial comparison cancels pointwise against the inverse
comparison in the first extending complex tangent frame. -/
theorem roundGraphSpatialAlignedFirstComplexFrame_apply_compensated
    (q : ChordInterval × ChordInterval) (x : H) :
    roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C q (a (C q x)) =
      roundGraphSpatialComplexFrame G φ u T (e.trans (realComplexReadout a))
        (modelCoordinates_readout_intertwines e he a) q (a x) := by
  change roundGraphSpatialComplexFrame G φ u T (e.trans (realComplexReadout a))
      (modelCoordinates_readout_intertwines e he a) q
      (a ((C q).symm (a.symm (a (C q x))))) = _
  rw [a.symm_apply_apply, (C q).symm_apply_apply]

/-- The compensated analytic boundary plane has exactly its original
physical image under the aligned first ambient frame. -/
theorem roundGraphSpatialAlignedFirstComplexFrame_map_compensatedPlane
    (q : ChordInterval × ChordInterval) (K : Submodule ℝ H) :
    ((K.map ((C q).toLinearMap.restrictScalars ℝ)).map
      (a.toLinearMap.restrictScalars ℝ)).map
      ((roundGraphSpatialAlignedFirstComplexFrame G φ u T e he a C q).toLinearMap.restrictScalars ℝ) =
        (K.map (a.toLinearMap.restrictScalars ℝ)).map
          ((roundGraphSpatialComplexFrame G φ u T (e.trans (realComplexReadout a))
            (modelCoordinates_readout_intertwines e he a) q).toLinearMap.restrictScalars ℝ) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact roundGraphSpatialAlignedFirstComplexFrame_apply_compensated G φ u T e he a C q x

end JainFirst.Floer.V4
