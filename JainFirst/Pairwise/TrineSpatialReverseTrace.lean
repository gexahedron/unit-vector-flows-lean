module

public import JainFirst.Pairwise.TrineSpatialInverseCoordinates
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Pairwise.TrineArcLabels
import all JainFirst.NativeInterface.V2.Data
import TauCeti.Topology.UniformlyLocallyConnected

/-!
# Reverse boundary traces in the original trine tube

The inverse displacement coordinates of the actual compact tube recover the
same moving boundary planes. A single ambient radius works along both
entire compactified boundary edges.
-/

public noncomputable section

open Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 125000

local notation "P" => TrineProduct
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Fibre" => TrineArcFibre
local notation "Features" => TrineSpatialFeatures
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "i" => trineSpatialInclusion

/-- The actual ambient inclusion preserves the original product metric. -/
theorem trineSpatialInclusion_dist (x y : P) : dist (i x) (i y) = dist x y := by
  rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro j
    fin_cases j
    · change ‖(x.1 : Vec3) - (y.1 : Vec3)‖ ≤
        max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2))
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        (le_max_left (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)))
    · change ‖(x.2.1 : Vec3) - (y.2.1 : Vec3)‖ ≤
        max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2))
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        ((le_max_left (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)).trans (le_max_right (dist x.1 y.1) _))
    · change ‖(x.2.2 : Vec3) - (y.2.2 : Vec3)‖ ≤
        max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2))
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        ((le_max_right (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)).trans (le_max_right (dist x.1 y.1) _))
  · apply max_le
    · exact norm_le_pi_norm (i x - i y) 0
    · exact max_le (norm_le_pi_norm (i x - i y) 1) (norm_le_pi_norm (i x - i y) 2)

private theorem trineArcBrane_support_uniformlyLocallyConnected (side : Bool) :
    IsUniformlyLocallyConnected (trineArcBrane side).support := by
  let B := trineArcBrane side
  let : B.model.Boundaryless := trineArcBrane_boundaryless side
  let : LocallyConnectedSpace B.chartSpace := B.model.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace B.carrier := ChartedSpace.locallyConnectedSpace B.chartSpace B.carrier
  have he := (trineArcBrane_isSmoothEmbedding side).isEmbedding
  let : LocallyConnectedSpace B.support := he.toHomeomorph.symm.locallyConnectedSpace
  exact (trineArcBrane_isCompact side).isUniformlyLocallyConnected

variable (f : C(Square, P)) (T : StripProductTransport (trineSpatialIndexedMap f))
  (hEdge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support)

local notation "a" => trineSpatialFeatures f T
local notation "Plane" => trineSpatialPlanes f T hEdge

/-- Exact inverse coordinates take nearby physical brane points into the
original trace planes, uniformly on both full boundary edges. -/
theorem exists_trineSpatialRecovery_boundary_radius
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ Plane)
    (hTube : S.compactTube = trineSpatialCompactTube f T)
    {ρ : ℝ} (hρ : 0 < ρ) {U : Set Features} (Q : Features × Ambient → Fibre)
    (hRange : range a ⊆ U) (hQ : ContinuousOn Q (U ×ˢ ball 0 ρ))
    (hCenter : ∀ q : Square, Q (a q, 0) = 0)
    (hRecover : ∀ (q : Square) (y : P), ‖i y - i (f q)‖ < ρ →
      Q (a q, i y - i (f q)) ∈ ball (0 : Fibre) S.radius ∧
      trineSpatialCompactTube f T (q, Q (a q, i y - i (f q))) = y) :
    ∃ ε > (0 : ℝ), ε ≤ ρ ∧ ∀ (side : Bool) (s : ℝ) (y : P),
      y ∈ (trineArcBrane side).support →
      ‖i y - i (f (trineSpatialEdge side s))‖ < ε →
      Q (a (trineSpatialEdge side s), i y - i (f (trineSpatialEdge side s))) ∈ Plane side s := by
  have hLoc (side : Bool) : IsUniformlyLocallyConnected (trineArcBrane side).support :=
    trineArcBrane_support_uniformlyLocallyConnected side
  choose η hη hJoin using fun side : Bool ↦ (hLoc side).exists_isConnected (half_pos hρ)
  let ε := min ρ (min (η false) (η true))
  have hε : 0 < ε := lt_min hρ (lt_min (hη false) (hη true))
  have hεη (side : Bool) : ε ≤ η side := (min_le_right _ _).trans (by cases side <;> simp)
  refine ⟨ε, hε, min_le_left _ _, fun side s y hy hNear ↦ ?_⟩
  let q := trineSpatialEdge side s
  let p : P := f q
  let w : Point := (s, if side then 1 else 0)
  let tube (z : Fibre) := S.tube (w, z)
  let read (z : P) : Fibre := Q (a q, i z - i p)
  have hp : p ∈ (trineArcBrane side).support := hEdge side s
  have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
  have hq : (stripParameter w.1, chordParameter w.2) = q := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    cases side
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  have hPull (z : Fibre) : tube z = trineSpatialCompactTube f T (q, z) := by
    change S.tube (w, z) = _
    rw [← S.compactTube_pullback, hTube, hq]
  have hdist : dist p y < η side := by
    rw [dist_comm, ← trineSpatialInclusion_dist, dist_eq_norm]
    exact hNear.trans_le (hεη side)
  obtain ⟨C, hCS, hC, hpC, hyC, hSmall⟩ := hJoin side p hp y hy hdist
  have hClose (z : P) (hz : z ∈ C) : ‖i z - i p‖ < ρ := by
    rw [← dist_eq_norm, trineSpatialInclusion_dist]
    exact (hSmall z hz p hpC).trans_lt (half_lt_self hρ)
  have hRead : ContinuousOn read C := by
    apply hQ.comp (continuous_const.prodMk (contMDiff_trineSpatialInclusion.continuous.sub
      continuous_const)).continuousOn
    intro z hz
    exact ⟨hRange (mem_range_self q), mem_ball_zero_iff.mpr (hClose z hz)⟩
  have hBall : MapsTo read C (ball 0 S.radius) := fun z hz ↦ (hRecover q z (hClose z hz)).1
  have hRec (z : P) (hz : z ∈ C) : tube (read z) = z :=
    (hPull (read z)).trans (hRecover q z (hClose z hz)).2
  have hInit : read p ∈ Plane side s := by
    change Q (a q, i p - i p) ∈ Plane side s
    rw [sub_self, hCenter]
    exact Submodule.zero_mem _
  have hFibre : ContDiff ℝ ∞ (fun z : Fibre ↦ (w, z)) := contDiff_const.prodMk contDiff_id
  have hSmooth : ContMDiffOn 𝓘(ℝ, Fibre) Iₛ ∞ tube (ball 0 S.radius) :=
    S.tube_smooth.comp hFibre.contMDiff.contMDiffOn fun _ hz ↦ ⟨hw, hz⟩
  have hSupport (z : Fibre) (hz : z ∈ (Plane side s : Set Fibre) ∩ ball 0 S.radius) :
      tube z ∈ (trineArcBrane side).support := by
    rw [hPull, trineArcBrane_support]
    exact trineSpatialCompactTube_boundary f T hEdge side s z hz.1
  let B := trineArcBrane side
  let : B.model.Boundaryless := trineArcBrane_boundaryless side
  let : IsManifold B.model ∞ B.carrier := trineArcBrane_isManifold side
  let : FiniteDimensional ℝ B.modelSpace := inferInstanceAs (FiniteDimensional ℝ (Fin 3 → ℝ))
  have hLocal (z : Fibre) (hz : z ∈ (Plane side s : Set Fibre) ∩ ball 0 S.radius) :
      tube '' ((Plane side s : Set Fibre) ∩ ball 0 S.radius) ∈ 𝓝[B.support] (tube z) := by
    apply spatialFiberBoundary_image_mem_nhdsWithin B (trineArcBrane_isSmoothEmbedding side)
      tube (Plane side s) S.radius hSmooth hSupport
      ((trineSpatialPlanes_finrank f T hEdge side s).trans (trineArcBrane_finrank side).symm) hz.1 hz.2
    intro v v' hv
    apply (S.tube_frame w z hz.2).symm.injective
    rw [S.tube_frame_symm w z hz.2 v, S.tube_frame_symm w z hz.2 v']
    exact hv
  exact spatialFiberBoundary_recovery_mem_of_isConnected (Plane side s) S.radius tube read
    hC hCS hpC hyC hRead hBall hRec hInit (S.tube_injective w) hLocal

end JainFirst.Pairwise.TrineAmbient
