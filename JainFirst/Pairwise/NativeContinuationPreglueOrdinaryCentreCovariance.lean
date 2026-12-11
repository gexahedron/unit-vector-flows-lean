module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound
public import JainFirst.Native.StripAnalysis.StripChartLocalInverse
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Comparison with the original ordinary centre coefficient in both directions

UNCOMPILED RESEARCH CANDIDATE.

The actual off-centre covariance has two reader corrections because the
preglue residual is not zero. The original ordinary finite coefficient
also differs from its centre coefficient. This file retains both errors
and derives the forward and reverse full-jet estimates. The constants
precede every actual preglue member, translation and recovery function.
The original ordinary tube, radius and weight remain fixed.

The geometric physical germ implies the neighborhood frame inverse
identity used for the full jet. No desired coefficient defect bound,
constant-frame approximation, or replacement recovery is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)
open JainFirst.Native.StripAnalysis (stripFibreJetField_leftInverse_of_eventually)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance centreCovarianceJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : Floer.StripData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  {K : Floer.ContinuationData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, (Dart E → UnitSphere))}
  (A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion (Dart E)) F) (C : CompletedPhysicalSection G φ axes u δ)

set_option Elab.async false in
/-- Both comparison directions use the original ordinary centre symbol.
The displayed norms of the actual frame and its full jet are retained;
subsequent uniform estimates must bound those same fields. -/
theorem exists_originalOrdinary_centreCovariance_bound
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    ∃ r > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ (centre : C(Square, Pt))
        (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
        (shift : ℝ) (ξ : Point → Fibre) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ ξ z → ‖ξ z‖ ≤ r →
        ∀ (S : Set ℝ), K.ExactOnStripData P S → z.1 ∈ S →
        ((fun q ↦ C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z] stripMap centre) →
        let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
        let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
        let rphys : Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap centre z)
          (continuationNativeResidual K centre z)
        let e := ‖ξ z‖ + ‖fderiv ℝ ξ z‖
        ∀ j : Fibre × Fibre × Fibre,
          (‖spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0
                (stripFibreJetField M z j) -
              M z (ordinaryFiniteFirstJet G φ axes u C (z + (shift, 0)) 0 0 j)‖ ≤
            B * ((1 + ‖M z‖ * ‖N z‖) * ‖rphys‖ * ‖stripFibreJetField M z‖ +
              ‖M z‖ * e) * ‖j‖) ∧
          (‖ordinaryFiniteFirstJet G φ axes u C (z + (shift, 0)) 0 0
                (stripFibreJetField N z j) -
              N z (spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0 j)‖ ≤
            B * (e * ‖stripFibreJetField N z‖ +
              ‖N z‖ * (1 + ‖M z‖ * ‖N z‖) * ‖rphys‖) * ‖j‖) := by
  obtain ⟨r₁, hr₁, B₁, hB₁, hReader⟩ :=
    exists_uniform_actualOffCentre_readerCorrection_bound G φ axes u A C hH
  obtain ⟨B₂, hB₂, hCoefficient⟩ :=
    exists_originalOrdinary_finiteFirstJet_bound G φ axes u C
  let r := min r₁ (C.tube.radius / 2)
  let B := max B₁ B₂ + 1
  have hr : 0 < r := lt_min hr₁ (half_pos C.tube.radius_pos)
  have hB : 0 < B := by
    have := hB₁.trans_le (le_max_left B₁ B₂)
    dsimp [B]
    linarith
  have hB₁B : B₁ ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hB₂B : B₂ ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨r, hr, B, hB, fun centre W shift ξ z hz hξ hsmall S hExact hzS hGerm ↦ ?_⟩
  let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
  let JM := stripFibreJetField M z
  let JN := stripFibreJetField N z
  let Dpre := spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0
  let Doff := ordinaryFiniteFirstJet G φ axes u C (z + (shift, 0))
    (ξ z) (fderiv ℝ ξ z (0, 1))
  let Dord := ordinaryFiniteFirstJet G φ axes u C (z + (shift, 0)) 0 0
  let rphys : Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap centre z)
    (continuationNativeResidual K centre z)
  let e := ‖ξ z‖ + ‖fderiv ℝ ξ z‖
  let d := 1 + ‖M z‖ * ‖N z‖
  have he : 0 ≤ e := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsmall₁ : ‖ξ z‖ ≤ r₁ := hsmall.trans (min_le_left _ _)
  have hsmall₂ : ‖ξ z‖ ≤ C.tube.radius / 2 := hsmall.trans (min_le_right _ _)
  have hx : ξ z ∈ ball (0 : Fibre) C.tube.radius :=
    mem_ball_zero_iff.mpr (hsmall₂.trans_lt (half_lt_self C.tube.radius_pos))
  have hBall : ∀ᶠ q in 𝓝 z, ξ q ∈ ball (0 : Fibre) C.tube.radius :=
    hξ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx)
  obtain ⟨hM, hN⟩ := actualOffCentreReadout_contDiffAt G φ axes u A C W shift ξ hz hξ hx
  have hInverseNear : ∀ᶠ q in 𝓝 z, LeftInverse (N q) (M q) ∧ LeftInverse (M q) (N q) := by
    filter_upwards [stripClosed_mem_nhds hz, hBall, hGerm] with q hq hqBall hqMap
    exact ⟨fun v ↦ (ordinaryOffCentreReadout_inverse G φ axes u A C W shift ξ
        hq hqBall hqMap v).1,
      fun v ↦ (ordinaryOffCentreReadout_inverse G φ axes u A C W shift ξ
        hq hqBall hqMap v).2⟩
  have hNM : LeftInverse (N z) (M z) := hInverseNear.self_of_nhds.1
  have hJNJM : LeftInverse JN JM :=
    stripFibreJetField_leftInverse_of_eventually
      (hM.differentiableAt (by simp)) (hN.differentiableAt (by simp))
      (hInverseNear.mono fun _ h ↦ h.1)
  have ht : ‖fderiv ℝ ξ z (0, 1)‖ ≤ ‖fderiv ℝ ξ z‖ := by
    simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one]
      using (fderiv ℝ ξ z).le_opNorm ((0, 1) : Point)
  have hCentre (j : Fibre × Fibre × Fibre) :
      ‖Doff j - Dord j‖ ≤ B * e * ‖j‖ := by
    apply (hCoefficient (z + (shift, 0)) (ξ z) (fderiv ℝ ξ z (0, 1)) hsmall₂ j).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg j)
    exact mul_le_mul hB₂B (add_le_add (le_refl _) ht)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hB.le
  have hCov (j : Fibre × Fibre × Fibre) :
      ‖Dpre j - M z (Doff (JN j))‖ ≤ B * d * ‖rphys‖ * ‖j‖ := by
    have hc := actualOffCentreFirstJet_covariance_with_residual G φ axes u A C W
      hH hExact shift ξ hz hzS hξ hx hGerm j
    have hr := hReader centre W shift ξ z hz hξ hx hsmall₁ S hExact hzS hGerm j
    have hDifference :
        Dpre j - M z (Doff (JN j)) =
          preglueAmbientReaderCorrection axes A (P := P) W z j.1 -
            M z (ordinaryOffCentreAmbientReaderCorrection G φ axes u C shift ξ z (N z j.1)) := by
      rw [show Dpre j = _ from hc]
      abel
    rw [hDifference]
    apply hr.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB₁B hd) (norm_nonneg rphys)) (norm_nonneg j)
  change ∀ j : Fibre × Fibre × Fibre,
    ‖Dpre (JM j) - M z (Dord j)‖ ≤
      B * (d * ‖rphys‖ * ‖JM‖ + ‖M z‖ * e) * ‖j‖ ∧
    ‖Dord (JN j) - N z (Dpre j)‖ ≤
      B * (e * ‖JN‖ + ‖N z‖ * d * ‖rphys‖) * ‖j‖
  intro j
  have hForwardEq :
      Dpre (JM j) - M z (Dord j) =
        (Dpre (JM j) - M z (Doff (JN (JM j)))) + M z (Doff j - Dord j) := by
    rw [hJNJM j, map_sub]
    abel
  have hReverseEq :
      Dord (JN j) - N z (Dpre j) =
        (Dord (JN j) - Doff (JN j)) - N z (Dpre j - M z (Doff (JN j))) := by
    rw [map_sub, hNM (Doff (JN j))]
    abel
  constructor
  · rw [hForwardEq]
    calc
      _ ≤ ‖Dpre (JM j) - M z (Doff (JN (JM j)))‖ + ‖M z (Doff j - Dord j)‖ :=
        norm_add_le _ _
      _ ≤ B * d * ‖rphys‖ * ‖JM j‖ + ‖M z‖ * (B * e * ‖j‖) :=
        add_le_add (hCov (JM j))
          (((M z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCentre j) (norm_nonneg _)))
      _ ≤ B * d * ‖rphys‖ * (‖JM‖ * ‖j‖) + ‖M z‖ * (B * e * ‖j‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (JM.le_opNorm j)
          (mul_nonneg (mul_nonneg hB.le hd) (norm_nonneg _))) (le_refl _)
      _ = B * (d * ‖rphys‖ * ‖JM‖ + ‖M z‖ * e) * ‖j‖ := by ring
  · rw [hReverseEq]
    calc
      _ ≤ ‖Dord (JN j) - Doff (JN j)‖ + ‖N z (Dpre j - M z (Doff (JN j)))‖ :=
        norm_sub_le _ _
      _ ≤ B * e * ‖JN j‖ + ‖N z‖ * (B * d * ‖rphys‖ * ‖j‖) :=
        add_le_add (by simpa only [norm_sub_rev] using hCentre (JN j))
          (((N z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCov j) (norm_nonneg _)))
      _ ≤ B * e * (‖JN‖ * ‖j‖) + ‖N z‖ * (B * d * ‖rphys‖ * ‖j‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (JN.le_opNorm j) (mul_nonneg hB.le he))
          (le_refl _)
      _ = B * (e * ‖JN‖ + ‖N z‖ * d * ‖rphys‖) * ‖j‖ := by ring

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
