module

public import JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialComplexFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTraceSpan
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTraceSpan
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.NativeInterface.V2.Application

/-!
# Physical boundary planes in the original-strip complex frame

The edge frame and the centre frame have the same actual vertical derivative.
Injectivity of the sphere inclusion therefore identifies their tangent images.
This converts the analytic trace planes directly into the genuine graph-brane
tangent planes used by the determinant sections.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "edge" b:max => ite (b = true) chordFinish chordStart
local notation "B" b:max => NativeInterface.V2.graphBranes G φ (V2.decoration (ite (b = true) Y X))

/-- The actual point of the original compactified strip on its labelled edge. -/
def roundGraphSpatialLabelPoint (side : Bool) (t : ChordInterval) :
    V2.graphLabels G (V2.decoration (if side then Y else X)) :=
  ⟨u.map (t, edge side), by cases side; exact u.atLower t; exact u.atUpper t⟩

/-- The two native frame formulas agree as real tangent vectors on the finite
boundary, since they are the same vertical derivative of the native tube. -/
theorem roundGraphSpatialCentreFrame_eq_edgeFrame (side : Bool) (s : ℝ) (x : Fibre) :
    (show Fibre from roundGraphSpatialCentreFrame G φ u T (stripParameter s, edge side) x) =
      (show Fibre from roundGraphSpatialEdgeFrame G φ u T side s x) := by
  let q : ChordInterval × ChordInterval := (stripParameter s, edge side)
  have hq : roundGraphSpatialFeatureMap G φ u T (s, roundGraphSpatialTraceTime side) =
      roundGraphSpatialFeatures G φ u T q := by
    unfold roundGraphSpatialFeatureMap
    rw [sideCoord]
  have h := roundGraphSpatialVertical_eq_edgeFrame G φ u T side s x
  rw [hq, roundGraphSpatialVertical_eq_centreFrame] at h
  let L (p : P) (y : Fibre) : Ambient :=
    mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) p y
  change L (u.map q) (roundGraphSpatialCentreFrame G φ u T q x) =
    L (roundGraphSpatialEdgePoint G φ u side s) (roundGraphSpatialEdgeFrame G φ u T side s x) at h
  rw [roundGraphSpatialEdgePoint_eq_section] at h
  have hN := congrArg (mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D)
    (sphereProductInclusion D (u.map q))) h
  rw [sphereProductNormalize_mfderiv_inclusion, sphereProductNormalize_mfderiv_inclusion] at hN
  exact hN

/-- Reading an actual analytic trace plane through the extending original-strip
frame gives precisely the tangent plane of the corresponding graph support. -/
theorem roundGraphSpatialComplexFrame_map_plane
    (e : Fibre ≃L[ℝ] (D → ℂ))
    (he : ∀ x, e (StripProductTransport.modelStructure
      (u := heightGraphStripStraightenedMap G X Y φ u) x) = Complex.I • e x)
    (side : Bool) (s : ℝ) :
    ((roundGraphSpatialPlanes G φ u T side s).map e.toLinearMap).map
      ((roundGraphSpatialComplexFrame G φ u T e he (stripParameter s, edge side)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      graphBraneComplexTangentPlane G φ (V2.decoration (if side then Y else X))
        (roundGraphSpatialLabelPoint G u side (stripParameter s)) := by
  let q : ChordInterval × ChordInterval := (stripParameter s, edge side)
  let p := roundGraphSpatialLabelPoint G u side (stripParameter s)
  let p' : (B side).support := ⟨p.val,
    (graphBranes_support G φ (V2.decoration (if side then Y else X))).symm ▸ p.property⟩
  have hp : (B side).embedding p'.property.choose = u.map q := p'.property.choose_spec
  have hB := graphBranes_valid G φ (V2.decoration (if side then Y else X))
  have hPhysical : (roundGraphSpatialPlanes G φ u T side s).map
      (roundGraphSpatialCentreFrame G φ u T q).toLinearMap =
      (B side).tangent p'.property.choose := by
    ext x
    rw [← tangentAt_iff_mem_tangent (B side) hB.2.1.isEmbedding.injective
      p'.property.choose hp]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := (roundGraphSpatialPlanes_mem G φ u T side s y).1 hy
      change (B side).TangentAt (roundGraphSpatialEdgePoint G φ u side s)
        (roundGraphSpatialEdgeFrame G φ u T side s y) at h
      rw [roundGraphSpatialEdgePoint_eq_section] at h
      change (B side).TangentAt (u.map q) (roundGraphSpatialCentreFrame G φ u T q y)
      have hF : (show Fibre from roundGraphSpatialCentreFrame G φ u T q y) =
          (show Fibre from roundGraphSpatialEdgeFrame G φ u T side s y) :=
        roundGraphSpatialCentreFrame_eq_edgeFrame G φ u T side s y
      exact Eq.mpr (congrArg (fun z : Fibre ↦ (B side).TangentAt (u.map q) z) hF) h
    · intro hx
      refine ⟨(roundGraphSpatialCentreFrame G φ u T q).symm x, ?_,
        (roundGraphSpatialCentreFrame G φ u T q).apply_symm_apply x⟩
      apply (roundGraphSpatialPlanes_mem G φ u T side s _).2
      rw [roundGraphSpatialEdgePoint_eq_section]
      have hF : (show Fibre from roundGraphSpatialEdgeFrame G φ u T side s
          ((roundGraphSpatialCentreFrame G φ u T q).symm x)) = x :=
        (roundGraphSpatialCentreFrame_eq_edgeFrame G φ u T side s _).symm.trans
          ((roundGraphSpatialCentreFrame G φ u T q).apply_symm_apply x)
      exact Eq.mpr (congrArg (fun z : Fibre ↦ (B side).TangentAt (u.map q) z) hF) hx
  change _ = sphereProductBraneComplexTangentPlane (B side) p'
  rw [sphereProductBraneComplexTangentPlane_eq_coordinate_map (B side) hB p']
  calc
    _ = ((roundGraphSpatialPlanes G φ u T side s).map
        (roundGraphSpatialCentreFrame G φ u T q).toLinearMap).map
          (sphereProductComplexCoordinateFrame D (u.map q)).toLinearMap := by
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      apply LinearMap.ext
      intro x
      change roundGraphSpatialComplexFrame G φ u T e he q (e x) = _
      rw [roundGraphSpatialComplexFrame_apply, e.symm_apply_apply]
      rfl
    _ = _ := congrArg (fun K : Submodule ℝ Fibre ↦
      K.map (sphereProductComplexCoordinateFrame D (u.map q)).toLinearMap) hPhysical

end JainFirst.Floer.V4
