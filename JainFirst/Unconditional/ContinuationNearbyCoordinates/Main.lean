module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformFrames
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.CoordinateJets
public import JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces

/-!
# Uniform coordinates in the same retained continuation family

One inverse is constructed over the compact feature set before the neck and
the nearby native strip. The original boundary-trace equivalences and the
physical ambient first jet then place its literal inverse coordinates in the
same weighted source. The ambient integrability prerequisite is discharged
from the original native end jets in the breaking-specific applications.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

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
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

/-- The original nearby-coordinate statement for one retained family.
The bound concerns the continuous coordinate values of the same state.
The constants precede both the neck and every native strip in its fibre. -/
def NearbyCoordinates
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) :
    Prop :=
  ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N : ℝ, ∃ hN : T.start ≤ N,
    ∀ (R : ℝ) (hR : N ≤ R) (v : ContinuationStrip K lower upper input output),
      dist v.map (preglue R) < η →
      ∃ y : StripW1p δ (T.frames R (hN.trans hR)).planes 4,
        y ∈ (T.frames R (hN.trans hR)).tube.region ∧
        y ∈ (T.frames R (hN.trans hR)).tube.core ∧
        (T.frames R (hN.trans hR)).tube.map y = v.map ∧
        ‖(T.frames R (hN.trans hR)).tube.fullBoundedValue y‖ ≤ C * dist v.map (preglue R)

/-- Uniform native inversion, the true reverse traces and physical weighted
first-jet integrability imply the original nearby-coordinate conclusion.
No small weighted norm is assumed. The `hMem` prerequisite is the actual
ambient difference, before any inverse coordinate has been constructed. -/
theorem nearbyCoordinates_of_ambientDifference
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ) (hIncl : Isometry incl) (B : BreakingBoundaryTraces T)
    (hActual : ∀ a ∈ T.coefficients.featureSet,
      ∃ x : M, T.coefficients.readout (a, 0) = incl x ∧
        ∃ e : X ≃L[ℝ] TangentSpace I x,
          fiberDerivative T.coefficients.readout (a, 0) =
            (mfderiv I 𝓘(ℝ, Amb) incl x).comp e.toContinuousLinearMap)
    (hMem : ∀ (R : ℝ), T.start ≤ R →
      ∀ v : ContinuationStrip K lower upper input output,
        MemLp (stripJet δ (fun z : Point ↦
          incl (stripMap v.map z) - incl (stripMap (preglue R) z))) 4 μ) :
    NearbyCoordinates T := by
  let A := T.coefficients
  obtain ⟨U, Q, ρ, C, hU, hKU, hρ, hC, hQ, hZero, hValue, hRecover⟩ :=
    exists_uniformNativeRecovery incl A.readout A.readout_smooth
      A.featureSet_compact hActual B.radius_pos
  let η := min (ρ / 2) (A.radius / (2 * C))
  have hη : 0 < η := lt_min (half_pos hρ) (div_pos A.radius_pos (by positivity))
  refine ⟨η, hη, C, hC, B.start, B.start_le, ?_⟩
  intro R hR v hv
  let Ws := T.frames R (B.start_le.trans hR)
  let a : Point → F := stripMap Ws.features
  let e : Point → Amb := fun z ↦ incl (stripMap v.map z) - incl (stripMap (preglue R) z)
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
    exact (incl.contMDiff.comp_contMDiffOn v.smooth).contDiffOn.sub
      (incl.contMDiff.comp_contMDiffOn hc).contDiffOn
  have heDist (z : Point) : ‖e z‖ ≤ dist v.map (preglue R) := by
    rw [show ‖e z‖ = dist (stripMap v.map z) (stripMap (preglue R) z) from by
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
      ξ z ∈ ball (0 : X) B.radius ∧ Ws.tube.tube (z, ξ z) = stripMap v.map z := by
    apply hRecover (a z) (hFeature z) (fun x ↦ Ws.tube.tube (z, x))
      (stripMap (preglue R) z) (stripMap v.map z)
    · rw [Ws.readout_tube z hz 0 (mem_ball_self A.radius_pos)]
      congr 1
      have h := Ws.tube.map_zero (stripParameter z.1, chordParameter z.2)
      rw [Ws.centre_map] at h
      exact (h.trans (Ws.tube.compactTube_pullback z 0)).symm
    · intro x hx
      exact Ws.readout_tube z hz x (ball_subset_ball B.radius_le hx)
    · exact mem_ball_zero_iff.mpr (heSmall z)
  have hplanes (s : ℝ) :
      ξ (s, 0) ∈ Ws.planes false s ∧ ξ (s, 1) ∈ Ws.planes true s := by
    have h0 : (s, (0 : ℝ)) ∈ Floer.closedStrip := by change (0 : ℝ) ∈ Icc 0 1; simp
    have h1 : (s, (1 : ℝ)) ∈ Floer.closedStrip := by change (1 : ℝ) ∈ Icc 0 1; simp
    constructor
    · apply (B.lower_iff R hR s _ (hRead _ h0).1).mp
      rw [(hRead _ h0).2]
      have hcp : chordParameter (0 : ℝ) = chordStart :=
        projIcc_of_mem zero_le_one chordStart.property
      simpa only [stripMap, hcp] using v.atLower (stripParameter s)
    · apply (B.upper_iff R hR s _ (hRead _ h1).1).mp
      rw [(hRead _ h1).2]
      have hcp : chordParameter (1 : ℝ) = chordFinish :=
        projIcc_of_mem zero_le_one chordFinish.property
      simpa only [stripMap, hcp] using v.atUpper (stripParameter s)
  have hBound (z : Point) (_hz : z ∈ Floer.closedStrip) :
      ‖ξ z‖ ≤ C * dist v.map (preglue R) :=
    (hValue (a z) (hFeature z) (e z) (mem_ball_zero_iff.mpr (heSmall z))).trans
      (mul_le_mul_of_nonneg_left (heDist z) hC.le)
  have hRadius : C * dist v.map (preglue R) < Ws.tube.radius := by
    rw [Ws.tube_radius]
    have hd : dist v.map (preglue R) < A.radius / (2 * C) :=
      hv.trans_le (min_le_right _ _)
    have hmul := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hd
    nlinarith [show 0 ≤ dist v.map (preglue R) from dist_nonneg]
  obtain ⟨y, hyR, hyC, hymap, hyBound, _⟩ := exists_weighted_state_of_coordinates
    Ws.tube hδ v.map ξ hξ hplanes (hMem R (B.start_le.trans hR) v)
      (fun z hz ↦ hξJet δ z hz)
      (mul_nonneg hC.le (show 0 ≤ dist v.map (preglue R) from dist_nonneg)) hRadius hBound
      (fun z hz ↦ (hRead z hz).2)
  exact ⟨y, hyR, hyC, hymap, hyBound⟩

end JainFirst.Unconditional.ContinuationNearbyCoordinates
