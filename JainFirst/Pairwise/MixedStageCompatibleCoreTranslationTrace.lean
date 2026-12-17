module

public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationField
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan
public import JainFirst.Floer.V4.PairExistence.StripLongitudinalTangents
import all JainFirst.Pairwise.MixedStageCompatibleCoreTranslationField
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.Strip

/-! The two physical boundary translation vectors lie in the actual curved
weighted trace planes, by the true original tube derivative. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 165000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {A : StripData (sphereProductForm (Dart E))} {stage : Finset E} {i o : mixedStageChord G A stage}
  (u : Strip A i o)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))

local notation "m" => MixedStageCompatibleCoreMap.ofStrip G u

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "phy" => stripMap u.map
local notation "ξ" => mixedStageCompatibleCoreTranslationField G φ axes u T
local notation "tr" => mixedStageCompatibleCoreSpatialTraceTime
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D)
local notation "planes" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual longitudinal field respects both native moving trace planes.
No differentiable orbit assumption is needed to obtain the boundary traces. -/
theorem mixedStageCompatibleCoreTranslationField_mem_planes
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T) :
    ∀ s : ℝ, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
  have hSide (b : Bool) (s : ℝ) : ξ (s, tr b) ∈ planes b s := by
    let L := mixedStageBoundaryBrane G φ stage b
    let z : Point := (s, tr b)
    have ht : tr b ∈ Icc (0 : ℝ) 1 := by cases b <;> norm_num [mixedStageCompatibleCoreSpatialTraceTime]
    have hz : z ∈ closedStrip := ht
    let y := mixedStageCompatibleCoreSpatialEdgePoint G axes m b s
    let W : Fibre := mfderivWithin 𝓘(ℝ, Point) Iₛ phy closedStrip z (1, 0)
    have hp (r : ℝ) : mixedStageCompatibleCoreSpatialEdgePoint G axes m b r = phy (r, tr b) :=
      (mixedStageCompatibleCoreSpatialEdgePoint_eq_section G axes m b r).trans
        (congrArg u.map (sideCoord b r).symm)
    have hRange (r : ℝ) : phy (r, tr b) ∈ L.support :=
      hp r ▸ mixedStageCompatibleCoreSpatialEdgePoint_support G φ axes m b r
    have hT : L.TangentAt y W := by
      change L.TangentAt (mixedStageCompatibleCoreSpatialEdgePoint G axes m b s) W
      rw [hp s]
      exact L.tangentAt_of_strip_longitudinal
        (mixedStageBoundaryBrane_valid G φ stage b).2.1.isSmoothEmbedding u.smooth ht hRange s
    have hTubePoint : S.tube (z, 0) = y :=
      (mixedStageCompatibleCoreTranslationTube_centre G φ axes u T S hTube z).trans (hp s).symm
    let e := S.tube_frame z 0 (mem_ball_self S.radius_pos)
    let E₀ := mixedStageCompatibleCoreSpatialEdgeFrame G axes m T b s
    have hField : ξ z = e W := by
      rw [mixedStageCompatibleCoreTranslationField_eq_mfderivWithin G φ axes u T S hTube hz,
        mixedStageCompatibleCoreTranslationTube_frame_zero G φ axes u T S hz]
      rfl
    let U : Fibre →L[ℝ] Ambient := dι y
    have hnorm (a : Fibre) : ‖U a‖ = ‖a‖ := norm_mvfderiv_sphereProductInclusion D y a
    have hI : Function.Injective U := (AddMonoidHomClass.isometry_of_norm U hnorm).injective
    have hE : E₀ (ξ z) = W := by
      apply hI
      have h₀ := mixedStageCompatibleCoreSpatialVertical_eq_edgeFrame G φ axes m T b s (ξ z)
      have h₁ := mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes m T S hTube z 0
        (mem_ball_self S.radius_pos) (ξ z)
      change U (E₀ (ξ z)) = U W
      calc
        _ = _ := h₀.symm
        _ = dι (S.tube (z, 0)) (e.symm (ξ z)) := h₁
        _ = U W := by
          rw [hField, e.symm_apply_apply]
          exact congrArg (fun p : P ↦ dι p W) hTubePoint
    apply (mixedStageCompatibleCoreSpatialPlanes_mem G φ axes m T b s (ξ z)).2
    change L.TangentAt y (E₀ (ξ z))
    rw [hE]
    exact hT
  exact fun s ↦ ⟨hSide false s, hSide true s⟩

end JainFirst.Pairwise
