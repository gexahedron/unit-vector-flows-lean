module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFrameChange
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The actual frame change preserves both original moving trace planes. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  (T' : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "P" => roundGraphSpatialPlanes G φ u T
local notation "Q" => roundGraphSpatialPlanes G φ v T'
local notation "B" a => graphBranes G φ (V2.decoration a)

variable {δ : ℝ}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (roundGraphSpatialPlanes G φ u T))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (roundGraphSpatialPlanes G φ v T'))
  (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
  (hTube' : S'.compactTube = roundGraphSpatialCompactTube G φ v T')
  (b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4)
  (c : StripW1p δ (roundGraphSpatialPlanes G φ v T') 4)
  (hb : b ∈ S.region) (hc : c ∈ S'.region) (hMap : S.map b = S'.map c)

include hTube hTube' hb hc hMap in
/-- A physical tangent represented in one boundary frame is represented
in the other boundary frame of the same brane at the same map point. -/
theorem roundGraphSpatialFrameChange_maps_planes
    (hTrace : ∀ (side : Bool) (s : ℝ)
      (a : TangentSpace (sphereProductModel (Dart E))
        (stripMap (S.map b) (s, if side then 1 else 0))),
      S.frame b (s, if side then 1 else 0) a ∈ P side s ↔
        (B (if side then Y else X)).TangentAt
          (stripMap (S.map b) (s, if side then 1 else 0)) a)
    (hTrace' : ∀ (side : Bool) (s : ℝ)
      (a : TangentSpace (sphereProductModel (Dart E))
        (stripMap (S'.map c) (s, if side then 1 else 0))),
      S'.frame c (s, if side then 1 else 0) a ∈ Q side s ↔
        (B (if side then Y else X)).TangentAt
          (stripMap (S'.map c) (s, if side then 1 else 0)) a)
    (hDomain' : ∀ z ∈ closedStrip,
      (roundGraphSpatialFeatureMap G φ v T' z, S'.fullBoundedValue c z) ∈
        roundGraphSpatialCoefficientDomain G φ v)
    (side : Bool) (s : ℝ) (a : Fibre) (ha : a ∈ P side s) :
    roundGraphSpatialFrameChange G φ u v T T' (S.fullBoundedValue b) (S'.fullBoundedValue c)
        (s, if side then 1 else 0) a ∈ Q side s := by
  let z : ℝ × ℝ := (s, if side then 1 else 0)
  have hz : z ∈ closedStrip := by cases side <;> simp [z, closedStrip]
  rw [roundGraphSpatialFrameChange_eq_frames G φ u v T T' S S'
    hTube hTube' b c hb hc hMap hz (hDomain' z hz)]
  change S'.frame c z ((S.frame b z).symm a) ∈ Q side s
  apply (hTrace' side s ((S.frame b z).symm a)).2
  rw [← hMap]
  apply (hTrace side s ((S.frame b z).symm a)).1
  change S.frame b z ((S.frame b z).symm a) ∈ P side s
  rw [(S.frame b z).apply_symm_apply]
  exact ha

end JainFirst.Floer.V4
