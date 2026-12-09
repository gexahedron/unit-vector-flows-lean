module

public import JainFirst.Unconditional.DiscFaceBoundaryTraces.SpatialBoundary
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWUniformFrames
public import JainFirst.Pairwise.TrineSpatialReverseTrace
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Pairwise.TrineArcLabels
import all JainFirst.NativeInterface.V2.Data

/-!
# Reverse traces in the original local-S disc-face family

The two fixed compact branes and the one supplied uniform-frame packet
give a common radius before every original face, node and positive scale.
The tube and trace plane are the exact projections of the same W.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBoundaryTraces

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open OrdinaryStage SelectedWeight DiscNonlinear NativeDiscFacePreglue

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

local notation "Fibre" => TrineArcFibre
local notation "SCh" => HamiltonianChord (F.data aL) globalTrine globalEquators

/-- Compactness of the actual local-S branes gives a common connected
neighbourhood modulus, without dependence on a pregluing node or scale. -/
theorem trineBoundary_support_uniformlyLocallyConnected (side : Bool) :
    IsUniformlyLocallyConnected (trineArcBrane side).support := by
  let B := trineArcBrane side
  let : B.model.Boundaryless := trineArcBrane_boundaryless side
  let : LocallyConnectedSpace B.chartSpace := B.model.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace B.carrier := ChartedSpace.locallyConnectedSpace B.chartSpace B.carrier
  have he := (trineArcBrane_isSmoothEmbedding side).isEmbedding
  let : LocallyConnectedSpace B.support := he.toHomeomorph.symm.locallyConnectedSpace
  exact (trineArcBrane_isCompact side).isUniformlyLocallyConnected

/-- The exact nonlinear trace and inverse coordinates on the local-S
rows of the same joint W, in its actual original completion. -/
def TrineBoundaryCoordinatesAt (W : RetainedJointOriginalDiscW P δ) (r : ℝ) : Prop :=
  ∀ (x : SCh) (faceSide : Bool)
    (b : RetainedOriginalTrineFaceFibre F aL x faceSide)
    (node ε : ℝ) (hε : 0 < ε) (side : Bool) (s : ℝ),
    let Q := (W.trineMeasured x faceSide b node ε hε).native
    ExactBoundaryCoordinates (fun v ↦ Q.tube.tube ((s, if side then 1 else 0), v))
      (Q.chart.planes side s) (trineArcBrane side).support Q.tube.radius r

/-- A single genuine reverse-trace radius for every original local-S
face and both boundary edges, with the original W and original U. -/
theorem exists_trine_boundary_coordinates
    (W : RetainedJointOriginalDiscW P δ) (U : RetainedJointOriginalUniformFrames W) :
    ∃ r > (0 : ℝ), r < W.radius ∧ TrineBoundaryCoordinatesAt W r := by
  classical
  let R := U.radius
  let L := U.bound
  have hR : 0 < R := U.radius_pos
  have hRW : R < W.radius := U.radius_lt_native
  have hL : 0 < L := U.bound_pos
  have hSide (side : Bool) := by
    let B := trineArcBrane side
    let : B.model.Boundaryless := trineArcBrane_boundaryless side
    let : IsManifold B.model ∞ B.carrier := trineArcBrane_isManifold side
    let : FiniteDimensional ℝ B.modelSpace := B.finiteDimension
    exact exists_uniform_spatial_boundary_radii B (trineArcBrane_isSmoothEmbedding side)
      (trineBoundary_support_uniformlyLocallyConnected side) hR hL
  choose η hη ρ hρ hρR hUse using hSide
  obtain ⟨r, hr, hMin⟩ := exists_finite_retainedDisc_common_radius one_pos
    (fun side : Bool ↦ min (η side) (ρ side))
    (fun side ↦ lt_min (hη side) (hρ side))
  have hrR : r < R := ((hMin false).trans (min_le_right _ _)).trans_lt (hρR false)
  refine ⟨r, hr, hrR.trans hRW, ?_⟩
  intro x faceSide b node ε hε side s
  let Q := (W.trineMeasured x faceSide b node ε hε).native
  let f := TrineFace.preglue b node hε
  let T := (W.trineFrames x faceSide b).transport node ε hε
  let b' : TrineFace.Fibre F aL x faceSide (trineNativeBoundaryMaslov faceSide) := b
  let hEdge := TrineFace.preglue_edges b' node hε
  let B := trineArcBrane side
  let w : ℝ × ℝ := (s, if side then 1 else 0)
  have hwStrip : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  have hCoord : (stripParameter w.1, chordParameter w.2) = trineSpatialEdge side s := by
    refine Prod.ext rfl ?_
    cases side
    · show chordParameter 0 = chordStart
      exact projIcc_of_mem _ chordStart.property
    · show chordParameter 1 = chordFinish
      exact projIcc_of_mem _ chordFinish.property
  have hRadius : Q.tube.radius = W.radius :=
    W.trineMeasured_original_radius x faceSide b node ε hε
  have hRad : R ≤ Q.tube.radius := by rw [hRadius]; exact hRW.le
  have hPlanes : Q.chart.planes = trineSpatialPlanes f T hEdge :=
    (W.trine x faceSide b node ε hε).property.1
  have hTube : Q.tube.compactTube = trineSpatialCompactTube f T :=
    (W.trine x faceSide b node ε hε).property.2.2.1
  have hPull (v : Fibre) : Q.tube.tube (w, v) =
      trineSpatialCompactTube f T (trineSpatialEdge side s, v) := by
    rw [← Q.tube.compactTube_pullback, hTube, hCoord]
  have hDim : finrank ℝ (Q.chart.planes side s) = finrank ℝ B.modelSpace := by
    rw [hPlanes]
    exact (trineSpatialPlanes_finrank f T hEdge side s).trans (trineArcBrane_finrank side).symm
  have hForward (v : Fibre) (hv : v ∈ Q.chart.planes side s)
      (_ : v ∈ ball (0 : Fibre) R) : Q.tube.tube (w, v) ∈ B.support := by
    rw [hPull, trineArcBrane_support]
    apply trineSpatialCompactTube_boundary f T hEdge side s v
    simpa only [hPlanes] using hv
  have hBound (v : Fibre) (hv : v ∈ ball (0 : Fibre) R) :
      dist (Q.tube.tube (w, v)) (Q.tube.tube (w, 0)) ≤ L * ‖v‖ ∧
      ‖v‖ ≤ L * dist (Q.tube.tube (w, v)) (Q.tube.tube (w, 0)) := by
    simpa only [sub_zero, ← dist_eq_norm, trineSpatialInclusion_dist] using
      U.trineInverse ⟨x, faceSide, b⟩ node ε hε w hwStrip 0 (mem_ball_self hR) v hv
  obtain ⟨hCover, hTrace⟩ := hUse side δ Q.chart.planes Q.tube w hwStrip hRad
    (Q.chart.planes side s) hDim hForward hBound
  exact exactBoundaryCoordinates_of_cover (fun v : Fibre ↦ Q.tube.tube (w, v))
    (Q.chart.planes side s) B.support
    ((half_lt_self hR).le.trans hRad)
    ((hMin side).trans (min_le_left _ _))
    ((hMin side).trans (min_le_right _ _))
    (Q.tube.tube_injective w) hCover hTrace

end JainFirst.Unconditional.DiscFaceBoundaryTraces
