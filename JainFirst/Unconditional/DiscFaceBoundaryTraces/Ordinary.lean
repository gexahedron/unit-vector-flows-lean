module

public import JainFirst.Unconditional.DiscFaceBoundaryTraces.SpatialBoundary
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWUniformFrames
public import JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.NativeInterface.V2.Data

/-!
# Reverse traces in the original ordinary disc-face family

One positive radius is fixed before the stage, face, attaching node,
scale, boundary side and longitudinal coordinate.  Both the empty stage
and every proper stage use their literal rows of the supplied W.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBoundaryTraces

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise
open _root_.JainFirst.Pairwise.TrineAmbient
open OrdinaryStage SelectedWeight DiscNonlinear StageRegularity

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)

/-- The pointwise inverse and trace statements in the unchanged ordinary
rows of the original W, including its original completed trace planes. -/
def OrdinaryBoundaryCoordinatesAt (W : RetainedJointOriginalDiscW P δ) (r : ℝ) : Prop :=
  ∀ (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
    (node ε : ℝ) (hε : 0 < ε) (side : Bool) (s : ℝ),
    let Q := (W.ordinaryMeasured stage c node ε hε).native
    ExactBoundaryCoordinates (fun v ↦ Q.tube.tube ((s, if side then 1 else 0), v))
      (Q.chart.planes side s) (mixedStageBoundaryBrane G φ stage side).support
      Q.tube.radius r

/-- One radius works in the exact original ordinary family before all
nodes and every positive scale.  No inverse coordinate, tube or trace
plane is selected again. -/
theorem exists_ordinary_boundary_coordinates
    (W : RetainedJointOriginalDiscW P δ) (U : RetainedJointOriginalUniformFrames W) :
    ∃ r > (0 : ℝ), r < W.radius ∧ OrdinaryBoundaryCoordinatesAt W r := by
  classical
  let R := U.radius
  let L := U.bound
  have hR : 0 < R := U.radius_pos
  have hRW : R < W.radius := U.radius_lt_native
  have hL : 0 < L := U.bound_pos
  have hSide (j : Finset E × Bool) := by
    let B := mixedStageBoundaryBrane G φ j.1 j.2
    have hB := mixedStageBoundaryBrane_valid G φ j.1 j.2
    let : B.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ j.1 j.2
    let : IsManifold B.model ∞ B.carrier := hB.1
    let : FiniteDimensional ℝ B.modelSpace := B.finiteDimension
    exact exists_uniform_spatial_boundary_radii B hB.2.1.isSmoothEmbedding
      (mixedStageBoundaryBrane_support_uniformlyLocallyConnected G φ j.1 j.2) hR hL
  choose η hη ρ hρ hρR hUse using hSide
  obtain ⟨r, hr, hMin⟩ := exists_finite_retainedDisc_common_radius one_pos
    (fun j : Finset E × Bool ↦ min (η j) (ρ j))
    (fun j ↦ lt_min (hη j) (hρ j))
  have hrR : r < R :=
    ((hMin (∅, false)).trans (min_le_right _ _)).trans_lt (hρR (∅, false))
  refine ⟨r, hr, hrR.trans hRW, ?_⟩
  intro stage c node ε hε side s
  let Q := (W.ordinaryMeasured stage c node ε hε).native
  let A := retainedNativeDiscAxes G φ axes εL stage
  let m := ordinaryDiscFaceCore c.2.2 node hε
  let T := ((W.ordinary stage).frames c).transport node ε hε
  let B := mixedStageBoundaryBrane G φ stage side
  let w : ℝ × ℝ := (s, if side then 1 else 0)
  let q : ChordInterval × ChordInterval :=
    (stripParameter s, if side then chordFinish else chordStart)
  have hwStrip : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  have hCoord : (stripParameter w.1, chordParameter w.2) = q := by
    refine Prod.ext rfl ?_
    cases side
    · show chordParameter 0 = chordStart
      exact projIcc_of_mem _ chordStart.property
    · show chordParameter 1 = chordFinish
      exact projIcc_of_mem _ chordFinish.property
  have hRadius : Q.tube.radius = W.radius :=
    W.ordinaryMeasured_original_radius stage c node ε hε
  have hRad : R ≤ Q.tube.radius := by rw [hRadius]; exact hRW.le
  have hPlanes : Q.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ A m T :=
    ((W.ordinary stage).rows c node ε hε).property.2.1
  have hTube : Q.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ A m T :=
    ((W.ordinary stage).rows c node ε hε).property.2.2.1
  have hPull (v : Fibre) : Q.tube.tube (w, v) =
      mixedStageCompatibleCoreSpatialCompactTube G φ A m T (q, v) := by
    rw [← Q.tube.compactTube_pullback, hTube, hCoord]
  have hDim : finrank ℝ (Q.chart.planes side s) = finrank ℝ B.modelSpace := by
    rw [hPlanes]
    exact mixedStageCompatibleCoreSpatialPlanes_finrank G φ A m T side s
  have hForward (v : Fibre) (hv : v ∈ Q.chart.planes side s)
      (_ : v ∈ ball (0 : Fibre) R) : Q.tube.tube (w, v) ∈ B.support := by
    rw [hPull]
    apply mixedStageCompatibleCoreSpatialCompactTube_boundary G φ A m T side s v
    simpa only [hPlanes] using hv
  have hBound (v : Fibre) (hv : v ∈ ball (0 : Fibre) R) :
      dist (Q.tube.tube (w, v)) (Q.tube.tube (w, 0)) ≤ L * ‖v‖ ∧
      ‖v‖ ≤ L * dist (Q.tube.tube (w, v)) (Q.tube.tube (w, 0)) := by
    dsimp only [Q, L, RetainedJointOriginalDiscW.ordinaryMeasured,
      RetainedNativeDiscSection.withConformalMeasure]
    simpa only [sub_zero, ← dist_eq_norm, mixedReadout_inclusion_dist] using
      U.ordinaryInverse ⟨stage, c⟩ node ε hε w hwStrip 0 (mem_ball_self hR) v hv
  obtain ⟨hCover, hTrace⟩ := hUse (stage, side) δ Q.chart.planes Q.tube w hwStrip hRad
    (Q.chart.planes side s) hDim hForward hBound
  exact exactBoundaryCoordinates_of_cover (fun v : Fibre ↦ Q.tube.tube (w, v))
    (Q.chart.planes side s) B.support
    ((half_lt_self hR).le.trans hRad)
    ((hMin (stage, side)).trans (min_le_left _ _))
    ((hMin (stage, side)).trans (min_le_right _ _))
    (Q.tube.tube_injective w) hCover hTrace

end JainFirst.Unconditional.DiscFaceBoundaryTraces
