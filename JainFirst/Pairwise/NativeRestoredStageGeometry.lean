module

public import JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Pairwise.MixedStageCompatibleCoreMap
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Native.BlockF2TraceBound

/-! Geometry of the original restored tube around an arbitrary smooth stage core. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "Dt" => Dart E
local notation "Pt" => (Dt → UnitSphere)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Iₛ" => sphereProductModel Dt

omit [Fintype V] [DecidableEq E] in
/-- The retained true first-jet background is smooth even when its centre
is a preglue rather than a solution of the equation. -/
theorem background_smooth {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (MixedStageCompatibleCoreMap.straightened m axes))
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip,
      background w = mixedStageCompatibleCoreSpatialJetAt G axes m T w) :
    ContDiffOn ℝ ∞ (background : Point → Jets) Floer.closedStrip := by
  have hχ := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  have hχd : ContDiffOn ℝ ∞
      (fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes m T)
        Floer.closedStrip) Floer.closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin uniqueDiffOn_closedStrip).1 hχ).2
  have h := hχ.prodMk ((hχd.clm_apply (contDiffOn_const (c := ((1, 0) : Point)))).prodMk
    (hχd.clm_apply (contDiffOn_const (c := ((0, 1) : Point)))))
  exact h.congr hJet

/-- The original moving trace plane is taken into the original physical
brane by the literal tube, including both closed-strip edges. -/
theorem trace {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (MixedStageCompatibleCoreMap.straightened m axes))
    {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := Pt) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (side : Bool) (s : ℝ) (x : Fibre)
    (hx : x ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T side s) :
    S.tube ((s, if side then 1 else 0), x) ∈
      range (SelectedStageZero.boundaryEmbedding G φ stage side) := by
  have ht : chordParameter (if side then (1 : ℝ) else 0) =
      (if side then chordFinish else chordStart) := by
    cases side <;> apply Subtype.ext <;> norm_num [projIcc]
  rw [← S.compactTube_pullback, hTube, ht]
  change mixedStageCompatibleCoreSpatialCompactTube G φ axes m T
    ((stripParameter s, if side then chordFinish else chordStart), x) ∈
      (mixedStageBoundaryBrane G φ stage side).support
  exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes m T side s x hx

end JainFirst.Pairwise.NativeRestoredStage
