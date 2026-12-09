module

public import JainFirst.Native.StripAnalysis.CoordinateJetControl
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialReverseTrace
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryEstimate
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryEstimate
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-! Pullback of genuine state neighborhoods to nearby weighted ambient jets. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "i" => sphereProductInclusion D
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "a" => roundGraphSpatialFeatures G φ u T
local notation "χ" => roundGraphSpatialFeatureMap G φ u T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- This chart reads physical maps from any parameter having these graph
supports. Near the center, its actual completed core state is bounded by the
original ambient growing weighted jet difference, uniformly across the maps. -/
theorem exists_roundGraphSpatialTube_weightedMapBall
    {δ : ℝ} (hδ : 0 ≤ δ)
    (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ u T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u T z) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ w : HeightGraphStripMap G X Y,
      let e := fun z : Point ↦ i (stripMap w.map z) - i (stripMap u.map z)
      ∀ hDiff : MemLp (stripJet δ e) 4 μ, ‖hDiff.toLp (stripJet δ e)‖ < η →
      ∃ b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4,
        b ∈ S.core ∧ S.map b = w.map ∧ ‖b‖ ≤ C * ‖hDiff.toLp (stripJet δ e)‖ := by
  obtain ⟨ρ, U, Q, hρ, hU, hKU, hQ, hzero, hRecover⟩ :=
    exists_roundGraphSpatialRecovery G φ u T (half_pos S.radius_pos)
  have hWide (q : Square) (y : P) (hy : ‖i y - i (u.map q)‖ < ρ) :
      Q (a q, i y - i (u.map q)) ∈ ball (0 : Fibre) S.radius ∧
      roundGraphSpatialCompactTube G φ u T (q, Q (a q, i y - i (u.map q))) = y := by
    exact ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecover q y hy).1,
      (hRecover q y hy).2⟩
  obtain ⟨ε, hε, _, hTrace⟩ := exists_roundGraphSpatialRecovery_boundary_radius
    G φ u T S hTube hρ Q hKU hQ.continuousOn hzero hWide
  obtain ⟨L, hL, hValueBound⟩ := exists_growingStrip_value_bound (E := Ambient) δ hδ
  let near := min (ρ / 2) ε
  have hNear : 0 < near := lt_min (half_pos hρ) hε
  let η := near / (1 + L)
  have hη : 0 < η := div_pos hNear (by linarith)
  obtain ⟨C, hC, hCoord⟩ := exists_stripCoordinateJet_bound hU
    (isCompact_range (roundGraphSpatialFeatures G φ u T).continuous) hKU hρ
    (contDiffOn_roundGraphSpatialFeatureMap G φ u T)
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2))
    (show 0 ≤ 2 * ‖background‖ by positivity)
    (fun _ hz ↦ norm_fderivWithin_roundGraphSpatialFeatureMap_le G φ u T background hJet hz)
    Q hQ (fun z _ ↦ hzero (stripParameter z.1, chordParameter z.2))
  refine ⟨η, hη, C, hC, fun w ↦ ?_⟩
  intro e hDiff hDiffNear
  have he : ContDiffOn ℝ ∞ e closedStrip :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn w.smooth).contDiffOn).sub
      (((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn)
  have hClose (z : Point) (hz : z ∈ closedStrip) : ‖e z‖ < near := by
    have hN : (1 + L) * ‖hDiff.toLp (stripJet δ e)‖ < near := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by linarith : 0 < 1 + L)).1 hDiffNear
    exact (hValueBound e _ (he.of_le (by simp)) hDiff.coeFn_toLp z hz).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith : L ≤ 1 + L) (norm_nonneg _)).trans_lt hN)
  let ξ (z : Point) := Q (χ z, e z)
  obtain ⟨hξ, hJetBound⟩ := hCoord e he
    (fun z hz ↦ (hClose z hz).le.trans (min_le_left _ _))
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hplanes (s : ℝ) : ξ (s, 0) ∈ roundGraphSpatialPlanes G φ u T false s ∧
      ξ (s, 1) ∈ roundGraphSpatialPlanes G φ u T true s := by
    have h₀ := hTrace false s (w.map (stripParameter s, chordStart))
      (by rw [graphBranes_support]; exact w.atLower (stripParameter s))
    have h₁ := hTrace true s (w.map (stripParameter s, chordFinish))
      (by rw [graphBranes_support]; exact w.atUpper (stripParameter s))
    have h₀' := (hClose (s, 0) (by simp [closedStrip])).trans_le (min_le_right _ _)
    have h₁' := (hClose (s, 1) (by simp [closedStrip])).trans_le (min_le_right _ _)
    constructor
    · change Q (a (stripParameter s, chordParameter 0), e (s, 0)) ∈ _
      simpa [e, stripMap, hp₀] using h₀ (by simpa [e, stripMap, hp₀] using h₀')
    · change Q (a (stripParameter s, chordParameter 1), e (s, 1)) ∈ _
      simpa [e, stripMap, hp₁] using h₁ (by simpa [e, stripMap, hp₁] using h₁')
  obtain ⟨b, hbJet, hbBound⟩ := exists_stripW1p_of_coordinateJet_bound δ
    (roundGraphSpatialPlanes G φ u T) 4 (by norm_num) ξ hξ hplanes hDiff (hJetBound δ)
  have hRecovered (z : Point) (hz : z ∈ closedStrip) :
      ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧ S.tube (z, ξ z) = stripMap w.map z := by
    have h := hRecover (stripParameter z.1, chordParameter z.2) (stripMap w.map z)
      ((hClose z hz).trans_le ((min_le_left _ _).trans (half_le_self hρ.le)))
    change ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧
      roundGraphSpatialCompactTube G φ u T ((stripParameter z.1, chordParameter z.2), ξ z) =
        stripMap w.map z at h
    rw [← hTube, S.compactTube_pullback] at h
    exact h
  have hbRegion : b ∈ S.region := by
    rw [S.region_eq_fullBoundedValue_preimage]
    apply mem_ball_zero_iff.2
    have hv : ‖S.fullBoundedValue b‖ ≤ S.radius / 2 := by
      apply (BoundedContinuousFunction.norm_le (half_pos S.radius_pos).le).2
      intro z
      rw [S.fullBoundedValue_apply, S.value_smooth ξ b hξ hbJet]
      exact (mem_ball_zero_iff.1 (hRecovered _ (closedStripValuePoint z).property).1).le
    exact hv.trans_lt (half_lt_self S.radius_pos)
  have hbCore : b ∈ S.core :=
    S.mem_core_of_fullBoundedValue_contDiffOn hδ hbRegion
      (hξ.congr (fun z hz ↦ S.fullBoundedValue_smooth ξ b hξ hbJet hz))
  exact ⟨b, hbCore, S.map_eq_of_smooth_representative b hbRegion ξ hξ hbJet w.map
    (fun z hz ↦ (hRecovered z hz).2), hbBound⟩

end JainFirst.Floer.V4
