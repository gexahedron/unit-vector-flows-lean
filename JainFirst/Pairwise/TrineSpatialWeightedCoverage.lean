module

public import JainFirst.Pairwise.TrineSpatialReverseTrace
public import JainFirst.Native.StripAnalysis.CoordinateJetControl
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Weighted recovery in the original trine tube

Small physical weighted ambient jets produce actual smooth-core states in
the given curved-boundary tube. The resulting state norm is bounded by the
ambient jet difference, independently of the equation or its parameter.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local notation "i" => trineSpatialInclusion
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (f : C(Square, P)) (T : StripProductTransport (trineSpatialIndexedMap f))

local notation "a" => trineSpatialFeatures f T
local notation "χ" => trineSpatialResidualFeatureMap f T

/-- The retained actual background controls both coordinate derivatives of
the original finite-feature map, including the strip-time coordinate. -/
theorem norm_fderivWithin_trineSpatialResidualFeatureMap_le
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = trineSpatialResidualJetAt f T z)
    {z : Point} (hz : z ∈ closedStrip) :
    ‖fderivWithin ℝ χ closedStrip z‖ ≤ 2 * ‖background‖ := by
  have h₀ : ‖fderivWithin ℝ χ closedStrip z (1, 0)‖ ≤ ‖background‖ := by
    have h := congrArg (fun q : Jets ↦ q.2.1) (hJet z hz)
    change (background z).2.1 = fderivWithin ℝ χ closedStrip z (1, 0) at h
    rw [← h]
    exact (norm_fst_le (background z).2).trans
      ((norm_snd_le (background z)).trans (background.norm_coe_le_norm z))
  have h₁ : ‖fderivWithin ℝ χ closedStrip z (0, 1)‖ ≤ ‖background‖ := by
    have h := congrArg (fun q : Jets ↦ q.2.2) (hJet z hz)
    change (background z).2.2 = fderivWithin ℝ χ closedStrip z (0, 1) at h
    rw [← h]
    exact (norm_snd_le (background z).2).trans
      ((norm_snd_le (background z)).trans (background.norm_coe_le_norm z))
  exact (norm_plane_linearMap_le_directions (fderivWithin ℝ χ closedStrip z)).trans
    ((add_le_add h₀ h₁).trans_eq (two_mul ‖background‖).symm)

variable (hf : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap f) closedStrip)
  (hEdge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support)

local notation "Plane" => trineSpatialPlanes f T hEdge

include hf in
/-- Nearby physical maps with the two actual brane traces have a smooth-core
state in this precise tube, with its original weighted norm quantitatively
controlled by their physical ambient jet difference. -/
theorem exists_trineSpatialTube_weightedMapBall
    {δ : ℝ} (hδ : 0 ≤ δ) (S : SpatialStripTube Iₛ (M := P) δ Plane)
    (hTube : S.compactTube = trineSpatialCompactTube f T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = trineSpatialResidualJetAt f T z) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ w : C(Square, P),
      ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap w) closedStrip →
      (∀ side s, w (trineSpatialEdge side s) ∈ (trineArcBrane side).support) →
      let e := fun z : Point ↦ i (stripMap w z) - i (stripMap f z)
      ∀ hDiff : MemLp (stripJet δ e) 4 μ, ‖hDiff.toLp (stripJet δ e)‖ < η →
      ∃ b : StripW1p δ Plane 4,
        b ∈ S.core ∧ S.map b = w ∧ ‖b‖ ≤ C * ‖hDiff.toLp (stripJet δ e)‖ := by
  obtain ⟨ρ, U, Q, hρ, hU, hKU, hQ, hzero, hRecover⟩ :=
    exists_trineSpatialInverseCoordinates f T (half_pos S.radius_pos)
  have hWide (q : Square) (y : P) (hy : ‖i y - i (f q)‖ < ρ) :
      Q (a q, i y - i (f q)) ∈ ball (0 : Fibre) S.radius ∧
      trineSpatialCompactTube f T (q, Q (a q, i y - i (f q))) = y := by
    exact ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecover q y hy).1,
      (hRecover q y hy).2⟩
  obtain ⟨ε, hε, _, hTrace⟩ := exists_trineSpatialRecovery_boundary_radius
    f T hEdge S hTube hρ Q hKU hQ.continuousOn hzero hWide
  obtain ⟨L, hL, hValueBound⟩ := exists_growingStrip_value_bound (E := Ambient) δ hδ
  let near := min (ρ / 2) ε
  have hNear : 0 < near := lt_min (half_pos hρ) hε
  let η := near / (1 + L)
  have hη : 0 < η := div_pos hNear (by linarith)
  obtain ⟨C, hC, hCoord⟩ := exists_stripCoordinateJet_bound hU
    (isCompact_range (trineSpatialFeatures f T).continuous) hKU hρ
    (contDiffOn_trineSpatialResidualFeatureMap f T hf)
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2))
    (show 0 ≤ 2 * ‖background‖ by positivity)
    (fun _ hz ↦ norm_fderivWithin_trineSpatialResidualFeatureMap_le f T background hJet hz)
    Q hQ (fun z _ ↦ hzero (stripParameter z.1, chordParameter z.2))
  refine ⟨η, hη, C, hC, fun w hw hEdges ↦ ?_⟩
  intro e hDiff hDiffNear
  have he : ContDiffOn ℝ ∞ e closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn hw).contDiffOn.sub
      (contMDiff_trineSpatialInclusion.comp_contMDiffOn hf).contDiffOn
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
  have hplanes (s : ℝ) : ξ (s, 0) ∈ Plane false s ∧ ξ (s, 1) ∈ Plane true s := by
    have h₀ := hTrace false s (w (trineSpatialEdge false s)) (hEdges false s)
    have h₁ := hTrace true s (w (trineSpatialEdge true s)) (hEdges true s)
    have h₀' := (hClose (s, 0) (by simp [closedStrip])).trans_le (min_le_right _ _)
    have h₁' := (hClose (s, 1) (by simp [closedStrip])).trans_le (min_le_right _ _)
    constructor
    · change Q (a (stripParameter s, chordParameter 0), e (s, 0)) ∈ _
      simpa [e, stripMap, hp₀, trineSpatialEdge] using
        h₀ (by simpa [e, stripMap, hp₀, trineSpatialEdge] using h₀')
    · change Q (a (stripParameter s, chordParameter 1), e (s, 1)) ∈ _
      simpa [e, stripMap, hp₁, trineSpatialEdge] using
        h₁ (by simpa [e, stripMap, hp₁, trineSpatialEdge] using h₁')
  obtain ⟨b, hbJet, hbBound⟩ := exists_stripW1p_of_coordinateJet_bound δ Plane 4 (by norm_num)
    ξ hξ hplanes hDiff (hJetBound δ)
  have hRecovered (z : Point) (hz : z ∈ closedStrip) :
      ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧ S.tube (z, ξ z) = stripMap w z := by
    have h := hRecover (stripParameter z.1, chordParameter z.2) (stripMap w z)
      ((hClose z hz).trans_le ((min_le_left _ _).trans (half_le_self hρ.le)))
    change ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧
      trineSpatialCompactTube f T ((stripParameter z.1, chordParameter z.2), ξ z) = stripMap w z at h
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
  have hbCore : b ∈ S.core := S.mem_core_of_fullBoundedValue_contDiffOn hδ hbRegion
    (hξ.congr (fun z hz ↦ S.fullBoundedValue_smooth ξ b hξ hbJet hz))
  exact ⟨b, hbCore, S.map_eq_of_smooth_representative b hbRegion ξ hξ hbJet w
    (fun z hz ↦ (hRecovered z hz).2), hbBound⟩

end JainFirst.Pairwise.TrineAmbient
