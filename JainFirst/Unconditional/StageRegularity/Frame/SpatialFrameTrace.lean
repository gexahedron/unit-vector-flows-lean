module

public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameChange
public import JainFirst.Unconditional.SelectedSection.Planes
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The mixed-stage frame change preserves both moving trace planes (package T1)

Mixed-stage analogue of `RoundGraphSpatialFrameTrace.lean`, for two compatible cores `m, m'` of the
same stage (the two boundary branes are `mixedStageBoundaryBrane G φ stage side`: the vertex brane
below, the stage brane above).

* `mixedStageCompatibleCoreSpatialFrameChange_maps_planes`: the template form, with the two trace
  hypotheses (the frame of each state takes its planes exactly to the brane tangents).
* `mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube`: the same conclusion for
  any two tubes with the canonical compact tubes at a weight `δ ≥ 0`; the trace hypotheses are
  discharged by `spatialStripTube_boundaryPlanes` (SelectedSection/Planes.lean:65), so no section
  chart (`SectionRealized`) is needed for either tube.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m m' : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))
  (T' : StripProductTransport (m'.straightened axes))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "P" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T
local notation "Q" => mixedStageCompatibleCoreSpatialPlanes G φ axes m' T'
local notation "Br" side => mixedStageBoundaryBrane G φ stage side

variable {δ : ℝ}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m' T'))
  (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
  (hTube' : S'.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m' T')
  (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4)
  (c : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m' T') 4)
  (hb : b ∈ S.region) (hc : c ∈ S'.region) (hMap : S.map b = S'.map c)

include hTube hTube' hb hc hMap in
/-- A physical tangent represented in one boundary frame is represented in the other boundary frame
of the same brane at the same map point (template form, with both trace hypotheses). -/
theorem mixedStageCompatibleCoreSpatialFrameChange_maps_planes
    (hTrace : ∀ (side : Bool) (s : ℝ)
      (a : TangentSpace Iₛ (stripMap (S.map b) (s, if side then 1 else 0))),
      S.frame b (s, if side then 1 else 0) a ∈ P side s ↔
        (Br side).TangentAt (stripMap (S.map b) (s, if side then 1 else 0)) a)
    (hTrace' : ∀ (side : Bool) (s : ℝ)
      (a : TangentSpace Iₛ (stripMap (S'.map c) (s, if side then 1 else 0))),
      S'.frame c (s, if side then 1 else 0) a ∈ Q side s ↔
        (Br side).TangentAt (stripMap (S'.map c) (s, if side then 1 else 0)) a)
    (hDomain' : ∀ z ∈ Floer.closedStrip,
      (mixedStageCompatibleCoreSpatialFeatureMap G axes m' T' z, S'.fullBoundedValue c z) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m')
    (side : Bool) (s : ℝ) (a : Fibre) (ha : a ∈ P side s) :
    mixedStageCompatibleCoreSpatialFrameChange G φ axes m m' T T' (S.fullBoundedValue b)
        (S'.fullBoundedValue c) (s, if side then 1 else 0) a ∈ Q side s := by
  let z : ℝ × ℝ := (s, if side then 1 else 0)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  rw [mixedStageCompatibleCoreSpatialFrameChange_eq_frames G φ axes m m' T T' S S'
    hTube hTube' b c hb hc hMap hz (hDomain' z hz)]
  change S'.frame c z ((S.frame b z).symm a) ∈ Q side s
  apply (hTrace' side s ((S.frame b z).symm a)).2
  rw [← hMap]
  apply (hTrace side s ((S.frame b z).symm a)).1
  change S.frame b z ((S.frame b z).symm a) ∈ P side s
  rw [(S.frame b z).apply_symm_apply]
  exact ha

include hTube hTube' hb hc hMap in
/-- The frame change preserves the moving trace planes for any two tubes with the canonical compact
tubes at a weight `δ ≥ 0`: the trace hypotheses of the template form hold for every state of the
tube region (`spatialStripTube_boundaryPlanes`). -/
theorem mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube (hδ : 0 ≤ δ)
    (hDomain' : ∀ z ∈ Floer.closedStrip,
      (mixedStageCompatibleCoreSpatialFeatureMap G axes m' T' z, S'.fullBoundedValue c z) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m')
    (side : Bool) (s : ℝ) (a : Fibre) (ha : a ∈ P side s) :
    mixedStageCompatibleCoreSpatialFrameChange G φ axes m m' T T' (S.fullBoundedValue b)
        (S'.fullBoundedValue c) (s, if side then 1 else 0) a ∈ Q side s :=
  mixedStageCompatibleCoreSpatialFrameChange_maps_planes G φ axes m m' T T' S S' hTube hTube' b c
    hb hc hMap
    (JainFirst.Unconditional.SelectedSection.spatialStripTube_boundaryPlanes G φ axes m T hδ S
      hTube b hb)
    (JainFirst.Unconditional.SelectedSection.spatialStripTube_boundaryPlanes G φ axes m' T' hδ S'
      hTube' c hc)
    hDomain' side s a ha

end JainFirst.Unconditional.StageRegularity
