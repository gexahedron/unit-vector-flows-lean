module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTraceSpan
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Data
import TauCeti.Topology.UniformlyLocallyConnected

/-!
# Reverse native trace membership for the same spatial recovery

On each physical boundary edge, the actual compact uniform recovery takes
nearby points of the correct graph brane into the exact moving trace
plane. One radius works on both entire edges.
-/

public noncomputable section

open Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Iₛ" => sphereProductModel D
local notation "i" => sphereProductInclusion D
local notation "a" => roundGraphSpatialFeatures G φ u T
local notation "Plane" => roundGraphSpatialPlanes G φ u T

private theorem graphBrane_support_uniformlyLocallyConnected (label : V2.Label) :
    IsUniformlyLocallyConnected (NativeInterface.V2.graphBranes G φ label).support := by
  let B₀ := NativeInterface.V2.graphBranes G φ label
  let : B₀.model.Boundaryless := graphBrane_model_boundaryless G φ label
  let : LocallyConnectedSpace B₀.chartSpace := B₀.model.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace B₀.carrier := ChartedSpace.locallyConnectedSpace B₀.chartSpace B₀.carrier
  have he := (graphBranes_embedded G φ label).2.1
  let : LocallyConnectedSpace B₀.support := he.toHomeomorph.symm.locallyConnectedSpace
  exact (graphBranes_embedded G φ label).2.2.isUniformlyLocallyConnected

private theorem graphBrane_model_finiteDimensional (label : V2.Label) :
    FiniteDimensional ℝ (NativeInterface.V2.graphBranes G φ label).modelSpace := by
  cases label <;> dsimp [NativeInterface.V2.graphBranes] <;> infer_instance

private theorem roundGraphInclusion_dist (x y : P) : dist (i x) (i y) = dist x y := by
  rw [dist_pi_def, dist_pi_def]
  rfl

/-- Any recovery satisfying the exact compactified fibre formula reads an
actual nearby brane point in the same trace plane, on a single smaller
ambient ball at every point of both boundaries. -/
theorem exists_roundGraphSpatialRecovery_boundary_radius
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    {ρ : ℝ} (hρ : 0 < ρ) {U : Set Features} (Q : Features × Ambient → Fibre)
    (hRange : range a ⊆ U) (hQ : ContinuousOn Q (U ×ˢ ball 0 ρ))
    (hCenter : ∀ q : Square, Q (a q, 0) = 0)
    (hRecover : ∀ (q : Square) (y : P), ‖i y - i (u.map q)‖ < ρ →
      Q (a q, i y - i (u.map q)) ∈ ball (0 : Fibre) S.radius ∧
      roundGraphSpatialCompactTube G φ u T (q, Q (a q, i y - i (u.map q))) = y) :
    ∃ ε > (0 : ℝ), ε ≤ ρ ∧
      ∀ (side : Bool) (s : ℝ) (y : P),
        y ∈ (graphBranes G φ (V2.decoration (if side then Y else X))).support →
        let q : Square := (stripParameter s, if side then chordFinish else chordStart)
        ‖i y - i (u.map q)‖ < ε → Q (a q, i y - i (u.map q)) ∈ Plane side s := by
  let B (side : Bool) := graphBranes G φ (V2.decoration (if side then Y else X))
  have hLoc (side : Bool) : IsUniformlyLocallyConnected (B side).support :=
    graphBrane_support_uniformlyLocallyConnected G φ _
  choose η hη hJoin using fun side : Bool ↦ (hLoc side).exists_isConnected (half_pos hρ)
  let ε := min ρ (min (η false) (η true))
  have hε : 0 < ε := lt_min hρ (lt_min (hη false) (hη true))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεη (side : Bool) : ε ≤ η side := (min_le_right _ _).trans (by cases side <;> simp)
  refine ⟨ε, hε, hερ, fun side s y hy ↦ ?_⟩
  dsimp only
  let q : Square := (stripParameter s, if side then chordFinish else chordStart)
  let p : P := u.map q
  let w : Point := (s, roundGraphSpatialTraceTime side)
  let f (z : Fibre) := S.tube (w, z)
  let read (z : P) : Fibre := Q (a q, i z - i p)
  have hp : p ∈ (B side).support := by
    rw [show p = roundGraphSpatialEdgePoint G φ u side s from
      (roundGraphSpatialEdgePoint_eq_section G φ u side s).symm]
    exact roundGraphSpatialEdgePoint_support G φ u side s
  have hw : w ∈ closedStrip := by cases side <;> simp [w, roundGraphSpatialTraceTime, closedStrip]
  have hPull (z : Fibre) : f z = roundGraphSpatialCompactTube G φ u T (q, z) := by
    change S.tube (w, z) = _
    rw [← S.compactTube_pullback, hTube, show (stripParameter w.1, chordParameter w.2) = q from
      sideCoord side s]
  intro hNear
  have hdist : dist p y < η side := by
    rw [dist_comm, ← roundGraphInclusion_dist, dist_eq_norm]
    exact hNear.trans_le (hεη side)
  obtain ⟨C, hCS, hC, hpC, hyC, hSmall⟩ := hJoin side p hp y hy hdist
  have hClose (z : P) (hz : z ∈ C) : ‖i z - i p‖ < ρ := by
    rw [← dist_eq_norm, roundGraphInclusion_dist]
    exact (hSmall z hz p hpC).trans_lt (half_lt_self hρ)
  have hRead : ContinuousOn read C := by
    apply hQ.comp (continuous_const.prodMk ((sphereProductInclusion_contMDiff D).continuous.sub
      continuous_const)).continuousOn
    intro z hz
    exact ⟨hRange (mem_range_self q), mem_ball_zero_iff.mpr (hClose z hz)⟩
  have hBall : MapsTo read C (ball 0 S.radius) := fun z hz ↦ (hRecover q z (hClose z hz)).1
  have hRec (z : P) (hz : z ∈ C) : f (read z) = z :=
    (hPull (read z)).trans (hRecover q z (hClose z hz)).2
  have hInit : read p ∈ Plane side s := by
    change Q (a q, i p - i p) ∈ Plane side s
    rw [sub_self, hCenter]
    exact Submodule.zero_mem _
  have hFibre : ContDiff ℝ ∞ (fun z : Fibre ↦ (w, z)) := contDiff_const.prodMk contDiff_id
  have hf : ContMDiffOn 𝓘(ℝ, Fibre) Iₛ ∞ f (ball 0 S.radius) :=
    S.tube_smooth.comp hFibre.contMDiff.contMDiffOn fun _ hz ↦ ⟨hw, hz⟩
  have hSupport (z : Fibre) (hz : z ∈ (Plane side s : Set Fibre) ∩ ball 0 S.radius) :
      f z ∈ (B side).support := by
    rw [hPull]
    exact roundGraphSpatialCompactTube_boundary G φ u T side s z hz.1
  let label := V2.decoration (if side then Y else X)
  let B₀ := B side
  have hB := graphBranes_valid G φ label
  let : B₀.model.Boundaryless := graphBrane_model_boundaryless G φ label
  let : IsManifold B₀.model ∞ B₀.carrier := hB.1
  let : FiniteDimensional ℝ B₀.modelSpace := graphBrane_model_finiteDimensional G φ label
  have hLocal (z : Fibre) (hz : z ∈ (Plane side s : Set Fibre) ∩ ball 0 S.radius) :
      f '' ((Plane side s : Set Fibre) ∩ ball 0 S.radius) ∈ 𝓝[B₀.support] (f z) := by
    apply spatialFiberBoundary_image_mem_nhdsWithin B₀ hB.2.1.isSmoothEmbedding f (Plane side s) S.radius
      hf hSupport (roundGraphSpatialPlanes_finrank G φ u T side s) hz.1 hz.2
    intro v v' hv
    apply (S.tube_frame w z hz.2).symm.injective
    rw [S.tube_frame_symm w z hz.2 v, S.tube_frame_symm w z hz.2 v']
    exact hv
  exact spatialFiberBoundary_recovery_mem_of_isConnected (Plane side s) S.radius f read hC hCS
    hpC hyC hRead hBall hRec hInit (S.tube_injective w) hLocal

end JainFirst.Floer.V4
