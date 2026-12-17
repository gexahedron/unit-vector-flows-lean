module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Main
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic

/-! Recover smooth weighted coordinates after the parameter-dependent shear has been undone. Only the original boundary supports and the smoothness of that map are needed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingEndCoverage

open ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}


theorem nearby_core
    (A : FixedCoefficients incl F) (δ : ℝ) (hδ : 0 ≤ δ) (hIncl : Isometry incl)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ A.radius)
    (hActual : ∀ a ∈ A.featureSet, ∃ x : M, A.readout (a, 0) = incl x ∧
        ∃ e : X ≃L[ℝ] TangentSpace I x,
          fiberDerivative A.readout (a, 0) =
            (mfderiv I 𝓘(ℝ, Amb) incl x).comp e.toContinuousLinearMap) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {K : ContinuationData form} {lower upper : ChordInterval → Set M}
        {lowerBrane upperBrane : ChordInterval → BraneData I M}
        {input output : C(ChordInterval, M)} {centre : C(Square,M)}
        (Ws : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre),
        (∀ s, ∀ w ∈ ball (0 : X) r,
          Ws.tube.tube ((s,0),w) ∈ lower (stripParameter s) ↔ w ∈ Ws.planes false s) →
        (∀ s, ∀ w ∈ ball (0 : X) r,
          Ws.tube.tube ((s,1),w) ∈ upper (stripParameter s) ↔ w ∈ Ws.planes true s) →
        ∀ v : C(Square,M), ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v) Floer.closedStrip →
          (∀ s, v (stripParameter s,chordStart) ∈ lower (stripParameter s)) →
          (∀ s, v (stripParameter s,chordFinish) ∈ upper (stripParameter s)) →
          MemLp (stripJet δ (fun z : Point ↦
            incl (stripMap v z) - incl (stripMap centre z))) 4 μ →
          dist v centre < η →
          ∃ y : StripW1p δ Ws.planes 4,
            y ∈ Ws.tube.region ∧ Ws.tube.map y = v ∧ y ∈ Ws.tube.core ∧
            ‖Ws.tube.fullBoundedValue y‖ ≤ C * dist v centre := by
  obtain ⟨U, Q, ρ, C, hU, hKU, hρ, hC, hQ, hZero, hValue, hRecover⟩ :=
    exists_uniformNativeRecovery incl A.readout A.readout_smooth
      A.featureSet_compact hActual hr
  let η := min (ρ / 2) (A.radius / (2 * C))
  have hη : 0 < η := lt_min (half_pos hρ) (div_pos A.radius_pos (by positivity))
  refine ⟨η,hη,C,hC,?_⟩
  intro K lower upper lo hi i o centre Ws hlo hhi v hs hl₀ hl₁ hMem hv
  let a : Point → F := stripMap Ws.features
  let e : Point → Amb := fun z ↦ incl (stripMap v z) - incl (stripMap (centre) z)
  let ξ : Point → X := fun z ↦ Q (a z, e z)
  have hFeature (z : Point) : a z ∈ A.featureSet := Ws.features_mem _
  have hDa (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ a Floer.closedStrip z‖ ≤ max A.jetBound 0 := by
    have h := Ws.background_mem z
    rw [Ws.background_eq z hz, A.backgroundSet_eq] at h
    exact (mem_closedBall_zero_iff.mp h.2).trans (le_max_left _ _)
  have heSmooth : ContDiffOn ℝ ∞ e Floer.closedStrip := by
    have hc := Ws.tube.map_smooth_on_core Ws.tube.zero_mem_core
    rw [Ws.centre_map] at hc
    exact (incl.contMDiff.comp_contMDiffOn hs).contDiffOn.sub
      (incl.contMDiff.comp_contMDiffOn hc).contDiffOn
  have heDist (z : Point) : ‖e z‖ ≤ dist v (centre) := by
    rw [show ‖e z‖ = dist (stripMap v z) (stripMap (centre) z) from by
      rw [← hIncl.dist_eq]
      exact (dist_eq_norm _ _).symm]
    exact ContinuousMap.dist_apply_le_dist (stripParameter z.1, chordParameter z.2)
  have heSmall (z : Point) : ‖e z‖ < ρ :=
    (heDist z).trans_lt (hv.trans_le (min_le_left _ _)) |>.trans (by linarith)
  have heHalf (z : Point) : ‖e z‖ ≤ ρ / 2 :=
    (heDist z).trans (hv.le.trans (min_le_left _ _))
  obtain ⟨J, _, hJet⟩ := exists_stripCoordinateJet_bound hU A.featureSet_compact hKU hρ
    Ws.features_smooth (fun z _ ↦ hFeature z) (le_max_right _ _)
    hDa Q hQ (fun z _ ↦ hZero (a z) (hFeature z))
  obtain ⟨hξ, hξJet⟩ := hJet e heSmooth (fun z _ ↦ heHalf z)
  have hRead (z : Point) (hz : z ∈ Floer.closedStrip) :
      ξ z ∈ ball (0 : X) r ∧ Ws.tube.tube (z, ξ z) = stripMap v z := by
    apply hRecover (a z) (hFeature z) (fun x ↦ Ws.tube.tube (z, x))
      (stripMap (centre) z) (stripMap v z)
    · rw [Ws.readout_tube z hz 0 (mem_ball_self A.radius_pos)]
      congr 1
      have h := Ws.tube.map_zero (stripParameter z.1, chordParameter z.2)
      rw [Ws.centre_map] at h
      exact (h.trans (Ws.tube.compactTube_pullback z 0)).symm
    · intro x hx
      exact Ws.readout_tube z hz x (ball_subset_ball hle hx)
    · exact mem_ball_zero_iff.mpr (heSmall z)
  have hplanes (s : ℝ) :
      ξ (s, 0) ∈ Ws.planes false s ∧ ξ (s, 1) ∈ Ws.planes true s := by
    have h0 : (s, (0 : ℝ)) ∈ Floer.closedStrip := by change (0 : ℝ) ∈ Icc 0 1; simp
    have h1 : (s, (1 : ℝ)) ∈ Floer.closedStrip := by change (1 : ℝ) ∈ Icc 0 1; simp
    constructor
    · apply (hlo s _ (hRead _ h0).1).mp
      rw [(hRead _ h0).2]
      have hcp : chordParameter (0 : ℝ) = chordStart :=
        projIcc_of_mem zero_le_one chordStart.property
      simpa only [stripMap, hcp] using hl₀ s
    · apply (hhi s _ (hRead _ h1).1).mp
      rw [(hRead _ h1).2]
      have hcp : chordParameter (1 : ℝ) = chordFinish :=
        projIcc_of_mem zero_le_one chordFinish.property
      simpa only [stripMap, hcp] using hl₁ s
  have hBound (z : Point) (_hz : z ∈ Floer.closedStrip) :
      ‖ξ z‖ ≤ C * dist v (centre) :=
    (hValue (a z) (hFeature z) (e z) (mem_ball_zero_iff.mpr (heSmall z))).trans
      (mul_le_mul_of_nonneg_left (heDist z) hC.le)
  have hRadius : C * dist v (centre) < Ws.tube.radius := by
    rw [Ws.tube_radius]
    have hd : dist v (centre) < A.radius / (2 * C) :=
      hv.trans_le (min_le_right _ _)
    have hmul := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hd
    nlinarith [show 0 ≤ dist v (centre) from dist_nonneg]
  obtain ⟨y, hyR, _, hymap, hyBound, _⟩ := exists_weighted_state_of_coordinates
    Ws.tube hδ v ξ hξ hplanes (hMem)
      (fun z hz ↦ hξJet δ z hz)
      (mul_nonneg hC.le (show 0 ≤ dist v (centre) from dist_nonneg)) hRadius hBound
      (fun z hz ↦ (hRead z hz).2)
  exact ⟨y,hyR,hymap,ContinuationBreakingZeroReadback.mem_core_of_smooth hδ Ws hyR (hymap.symm ▸ hs),hyBound⟩

end JainFirst.Unconditional.MovingEndCoverage
