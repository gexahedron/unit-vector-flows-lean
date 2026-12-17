module

public import JainFirst.Native.StripAnalysis.CoordinateJetControl
public import JainFirst.Unconditional.StageRegularity.Readout.ReverseTrace
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-!
# Weighted map balls of a mixed-stage centred tube (package W)

Mixed-stage analogue of `RoundGraphSpatialWeightedCoverage.lean`: around a compatible core `m` of a
stage (with a transport `T`, a tube `S` with the canonical compact tube and a bounded background
equal to the true jet on the closed strip), every compatible core `w` of the same stage whose
ambient weighted jet difference to `m` is small in `L⁴` is a state `b` of the smooth core of `S`
with the literal map of `w`, and `‖b‖` is bounded by a constant times that difference.

Inputs: the recovery of package T1 (`exists_mixedStageCompatibleCoreSpatialRecovery`), its
feature-map derivative bound (`norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le`), the
reverse trace (`exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius`) and the general
`exists_stripCoordinateJet_bound`, `exists_stripW1p_of_coordinateJet_bound`,
`exists_growingStrip_value_bound`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Weighted map ball.** The centred tube `S` of the compatible core `m` reads every compatible
core `w` of the same stage whose `L⁴` weighted ambient jet difference to `m` is below `η` as a state
`b` of its smooth core with the literal map of `w`, with `‖b‖ ≤ C · ‖difference‖`. -/
theorem exists_mixedStageCompatibleCoreSpatialTube_weightedMapBall
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    (background : ℝ × ℝ →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ w : MixedStageCompatibleCoreMap G stage,
      let e := fun z : ℝ × ℝ ↦ sphereProductInclusion (Dart E) (stripMap w.map z) -
        sphereProductInclusion (Dart E) (stripMap m.map z)
      ∀ hDiff : MemLp (stripJet δ e) 4 (volume.restrict Floer.openStrip),
        ‖hDiff.toLp (stripJet δ e)‖ < η →
      ∃ b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4,
        b ∈ S.core ∧ S.map b = w.map ∧ ‖b‖ ≤ C * ‖hDiff.toLp (stripJet δ e)‖ := by
  let i := sphereProductInclusion (Dart E)
  let a := mixedStageCompatibleCoreSpatialFeatures G axes m T
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes m T
  obtain ⟨ρ, U, Q, hρ, hU, hKU, hQ, hzero, hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m T (half_pos S.radius_pos)
  have hWide (q : ChordInterval × ChordInterval) (y : Dart E → UnitSphere)
      (hy : ‖i y - i (m.map q)‖ < ρ) :
      Q (a q, i y - i (m.map q)) ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius ∧
      mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (q, Q (a q, i y - i (m.map q))) = y :=
    ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecover q y hy).1, (hRecover q y hy).2⟩
  obtain ⟨ε, hε, _, hTrace⟩ := exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius
    G φ axes m T S hTube hρ Q hKU hQ.continuousOn hzero hWide
  obtain ⟨L, hL, hValueBound⟩ := exists_growingStrip_value_bound (E := Dart E → Vec3) δ hδ
  let near := min (ρ / 2) ε
  have hNear : 0 < near := lt_min (half_pos hρ) hε
  let η := near / (1 + L)
  have hη : 0 < η := div_pos hNear (by linarith)
  obtain ⟨C, hC, hCoord⟩ := exists_stripCoordinateJet_bound hU
    (isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes m T).continuous) hKU hρ
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T)
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2))
    (show 0 ≤ 2 * ‖background‖ by positivity)
    (fun _ hz ↦ norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m T
      background hJet hz)
    Q hQ (fun z _ ↦ hzero (stripParameter z.1, chordParameter z.2))
  refine ⟨η, hη, C, hC, fun w ↦ ?_⟩
  intro e hDiff hDiffNear
  have he : ContDiffOn ℝ ∞ e Floer.closedStrip :=
    (((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn w.smooth).contDiffOn).sub
      (((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn m.smooth).contDiffOn)
  have hClose (z : ℝ × ℝ) (hz : z ∈ Floer.closedStrip) : ‖e z‖ < near := by
    have hN : (1 + L) * ‖hDiff.toLp (stripJet δ e)‖ < near := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by linarith : 0 < 1 + L)).1 hDiffNear
    exact (hValueBound e _ (he.of_le (by simp)) hDiff.coeFn_toLp z hz).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith : L ≤ 1 + L) (norm_nonneg _)).trans_lt hN)
  let ξ (z : ℝ × ℝ) := Q (χ z, e z)
  obtain ⟨hξ, hJetBound⟩ := hCoord e he
    (fun z hz ↦ (hClose z hz).le.trans (min_le_left _ _))
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hplanes (s : ℝ) : ξ (s, 0) ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T false s ∧
      ξ (s, 1) ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T true s := by
    have h₀ := hTrace false s (w.map (stripParameter s, chordStart))
      (mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ w false (stripParameter s))
    have h₁ := hTrace true s (w.map (stripParameter s, chordFinish))
      (mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ w true (stripParameter s))
    have h₀' := (hClose (s, 0) (by simp [Floer.closedStrip])).trans_le (min_le_right _ _)
    have h₁' := (hClose (s, 1) (by simp [Floer.closedStrip])).trans_le (min_le_right _ _)
    constructor
    · change Q (a (stripParameter s, chordParameter 0), e (s, 0)) ∈ _
      simpa [e, stripMap, hp₀] using h₀ (by simpa [e, stripMap, hp₀] using h₀')
    · change Q (a (stripParameter s, chordParameter 1), e (s, 1)) ∈ _
      simpa [e, stripMap, hp₁] using h₁ (by simpa [e, stripMap, hp₁] using h₁')
  obtain ⟨b, hbJet, hbBound⟩ := exists_stripW1p_of_coordinateJet_bound δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T) 4 (by norm_num) ξ hξ hplanes hDiff
    (hJetBound δ)
  have hRecovered (z : ℝ × ℝ) (hz : z ∈ Floer.closedStrip) :
      ξ z ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) (S.radius / 2) ∧
        S.tube (z, ξ z) = stripMap w.map z := by
    have h := hRecover (stripParameter z.1, chordParameter z.2) (stripMap w.map z)
      ((hClose z hz).trans_le ((min_le_left _ _).trans (half_le_self hρ.le)))
    change ξ z ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) (S.radius / 2) ∧
      mixedStageCompatibleCoreSpatialCompactTube G φ axes m T
        ((stripParameter z.1, chordParameter z.2), ξ z) = stripMap w.map z at h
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

end JainFirst.Unconditional.StageRegularity
