module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery

/-!
# Actual off-centre frame comparisons on the continuation splice

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

Matched original end jets supply the recovered coordinate and its
first-jet decay. The displayed finite fields are opposite literal frame
compositions on the actual splice, with source bounds fixed before R.
No preglue equation, residual zero, trace extension, or weighted source
translation isometry is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E F X : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance actualOffCentreJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : StripData σ} {stage : Finset E} {δ : ℝ}
  {middle outer : mixedStageChord G P stage}
  {coordinates : ChordFlowCoordinates P G.vertexConstraint (edgeStage stage) middle.val X}
  {K : ContinuationData σ}
  {lower upper : ChordInterval → Set Pt}
  {lowerBrane upperBrane : ChordInterval → BraneData Iₛ Pt}

/-- The actual negative splice has mutually inverse readout fields
equal to the original off-centre ordinary and preglue frames, with
uniform full source first jets and exponentially small change from the
centre Gram expressions. All choices precede every admissible neck. -/
theorem exists_negative_actualOrdinary_offCentre_frame_bounds
    {input : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper input middle.val} {u : Strip P middle outer}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ openStrip, |z.1 + R / 2| ≤ 1 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
          (negativeOrdinaryAmbientDifference coordinates w u ι R)
        let W := T.frames R hR
        let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W R ξ
        let N := preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W R ξ
        let M₀ := ordinaryToPreglueReadout G φ axes u T.coefficients C W R
        let N₀ := preglueToOrdinaryReadout G φ axes u T.coefficients C W R
        ∃ hx : ξ z ∈ ball (0 : Fibre) C.tube.radius,
          (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
            (z + (R, 0)), ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
          C.tube.tube (z + (R, 0), ξ z) = stripMap (W.tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z] stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(rate * (R / 2)))) ∧
          M z = (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
            (C.tube.tube_frame (z + (R, 0)) (ξ z) hx :
              Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
          N z = (C.tube.tube_frame (z + (R, 0)) (ξ z) hx :
            Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
              (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
          (∀ v : Fibre, N z (M z v) = v ∧ M z (N z v) = v) ∧
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧
          (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) ∧
          (‖M z - M₀ z‖ + ‖fderiv ℝ M z - fderiv ℝ M₀ z‖ ≤
            B * Real.exp (-(rate * (R / 2)))) ∧
          (‖N z - N₀ z‖ + ‖fderiv ℝ N z - fderiv ℝ N₀ z‖ ≤
            B * Real.exp (-(rate * (R / 2)))) := by
  obtain ⟨Q, rate, hrate, hgap, Bstate, hBstate, hState⟩ :=
    exists_negative_actualOrdinary_spliceRecovery G φ axes T C hRate hcol
  obtain ⟨r, hr, Bframe, hBframe, hFrame⟩ :=
    exists_regional_preglue_ordinary_offCentre_readout_bounds G φ axes u T.coefficients C
  let B := max Bstate (max (2 * Bframe) (Bframe * Bstate))
  have hB : 0 < B := hBstate.trans_le (le_max_left _ _)
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bstate * Real.exp (-(rate * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul Bstate
  refine ⟨Q, rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hState, hexp.eventually (Iio_mem_nhds (lt_min hr zero_lt_one))]
    with R hStateR hsmall
  intro hR z hz hwindow
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
    (negativeOrdinaryAmbientDifference coordinates w u ι R)
  let W := T.frames R hR
  let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W R ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W R ξ
  obtain ⟨hBall, hDomain, hRead, hGerm, hSmooth, hSize⟩ := hStateR hR z hz hwindow
  have hξSmall : ‖ξ z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans
      (hsmall.le.trans (min_le_left _ _))
  have hJetOne : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ 1 :=
    hSize.trans (hsmall.le.trans (min_le_right _ _))
  obtain ⟨hM, hN, hMSize, hNSize, hMDelta, hNDelta⟩ :=
    hFrame (negativeBreakingPreglue coordinates w u R) W R ξ z hz hSmooth hξSmall
  have hPoint₀ : C.tube.tube (z + (R, 0), ξ z) =
      stripMap (negativeBreakingPreglue coordinates w u R) z := by
    simpa only [W, (T.frames R hR).centre_map] using hRead
  have hPoint : C.tube.tube (z + (R, 0), ξ z) =
      stripMap (negativeBreakingPreglue coordinates w u R) z := by
    exact hPoint₀
  have hFrames := ordinaryOffCentreReadout_eq_frames G φ axes u T.coefficients C W R ξ
    (Ioo_subset_Icc_self hz) hBall hPoint
  have hInverse := ordinaryOffCentreReadout_inverse G φ axes u T.coefficients C W R ξ
    (Ioo_subset_Icc_self hz) hBall hPoint
  have hAbsM : ‖M z‖ + ‖fderiv ℝ M z‖ ≤ B := by
    calc
      _ ≤ Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) := hMSize
      _ ≤ Bframe * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add_left hJetOne _) hBframe.le
      _ = 2 * Bframe := by ring
      _ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hAbsN : ‖N z‖ + ‖fderiv ℝ N z‖ ≤ B := by
    calc
      _ ≤ Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) := hNSize
      _ ≤ Bframe * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add_left hJetOne _) hBframe.le
      _ = 2 * Bframe := by ring
      _ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hDeltaSize : Bframe * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) ≤
      B * Real.exp (-(rate * (R / 2))) := by
    calc
      _ ≤ Bframe * (Bstate * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left hSize hBframe.le
      _ = (Bframe * Bstate) * Real.exp (-(rate * (R / 2))) := by ring
      _ ≤ B * Real.exp (-(rate * (R / 2))) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  have hStateBound : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
      B * Real.exp (-(rate * (R / 2))) :=
    hSize.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  exact ⟨hBall, hDomain, hRead, hGerm, hSmooth, hStateBound, hFrames.1, hFrames.2,
    hInverse, hM, hN, hAbsM, hAbsN, hMDelta.trans hDeltaSize, hNDelta.trans hDeltaSize⟩

/-- The actual positive splice has mutually inverse readout fields
equal to the original off-centre ordinary and preglue frames, with
uniform full source first jets and exponentially small change from the
centre Gram expressions. All choices precede every admissible neck. -/
theorem exists_positive_actualOrdinary_offCentre_frame_bounds
    {output : C(ChordInterval, Pt)}
    {w : ContinuationStrip K lower upper middle.val output} {u : Strip P outer middle}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ openStrip, |z.1 - R / 2| ≤ 1 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
          (positiveOrdinaryAmbientDifference coordinates w u ι R)
        let W := T.frames R hR
        let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W (-R) ξ
        let N := preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W (-R) ξ
        let M₀ := ordinaryToPreglueReadout G φ axes u T.coefficients C W (-R)
        let N₀ := preglueToOrdinaryReadout G φ axes u T.coefficients C W (-R)
        ∃ hx : ξ z ∈ ball (0 : Fibre) C.tube.radius,
          (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
            (z - (R, 0)), ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
          C.tube.tube (z - (R, 0), ξ z) = stripMap (W.tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q - (R, 0), ξ q)) =ᶠ[𝓝 z] stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(rate * (R / 2)))) ∧
          M z = (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
            (C.tube.tube_frame (z - (R, 0)) (ξ z) hx :
              Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
          N z = (C.tube.tube_frame (z - (R, 0)) (ξ z) hx :
            Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
              (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
          (∀ v : Fibre, N z (M z v) = v ∧ M z (N z v) = v) ∧
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧
          (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) ∧
          (‖M z - M₀ z‖ + ‖fderiv ℝ M z - fderiv ℝ M₀ z‖ ≤
            B * Real.exp (-(rate * (R / 2)))) ∧
          (‖N z - N₀ z‖ + ‖fderiv ℝ N z - fderiv ℝ N₀ z‖ ≤
            B * Real.exp (-(rate * (R / 2)))) := by
  obtain ⟨Q, rate, hrate, hgap, Bstate, hBstate, hState⟩ :=
    exists_positive_actualOrdinary_spliceRecovery G φ axes T C hRate hcol
  obtain ⟨r, hr, Bframe, hBframe, hFrame⟩ :=
    exists_regional_preglue_ordinary_offCentre_readout_bounds G φ axes u T.coefficients C
  let B := max Bstate (max (2 * Bframe) (Bframe * Bstate))
  have hB : 0 < B := hBstate.trans_le (le_max_left _ _)
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bstate * Real.exp (-(rate * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul Bstate
  refine ⟨Q, rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hState, hexp.eventually (Iio_mem_nhds (lt_min hr zero_lt_one))]
    with R hStateR hsmall
  intro hR z hz hwindow
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
    (positiveOrdinaryAmbientDifference coordinates w u ι R)
  let W := T.frames R hR
  let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W (-R) ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W (-R) ξ
  obtain ⟨hBall, hDomain, hRead, hGerm, hSmooth, hSize⟩ := hStateR hR z hz hwindow
  have hξSmall : ‖ξ z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans
      (hsmall.le.trans (min_le_left _ _))
  have hJetOne : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ 1 :=
    hSize.trans (hsmall.le.trans (min_le_right _ _))
  obtain ⟨hM, hN, hMSize, hNSize, hMDelta, hNDelta⟩ :=
    hFrame (positiveBreakingPreglue coordinates w u R) W (-R) ξ z hz hSmooth hξSmall
  have hPoint₀ : C.tube.tube (z - (R, 0), ξ z) =
      stripMap (positiveBreakingPreglue coordinates w u R) z := by
    simpa only [W, (T.frames R hR).centre_map] using hRead
  have hPoint : C.tube.tube (z + ((-R), 0), ξ z) =
      stripMap (positiveBreakingPreglue coordinates w u R) z := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hPoint₀
  have hFrames := ordinaryOffCentreReadout_eq_frames G φ axes u T.coefficients C W (-R) ξ
    (Ioo_subset_Icc_self hz) hBall hPoint
  have hInverse := ordinaryOffCentreReadout_inverse G φ axes u T.coefficients C W (-R) ξ
    (Ioo_subset_Icc_self hz) hBall hPoint
  have hAbsM : ‖M z‖ + ‖fderiv ℝ M z‖ ≤ B := by
    calc
      _ ≤ Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) := hMSize
      _ ≤ Bframe * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add_left hJetOne _) hBframe.le
      _ = 2 * Bframe := by ring
      _ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hAbsN : ‖N z‖ + ‖fderiv ℝ N z‖ ≤ B := by
    calc
      _ ≤ Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) := hNSize
      _ ≤ Bframe * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add_left hJetOne _) hBframe.le
      _ = 2 * Bframe := by ring
      _ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hDeltaSize : Bframe * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) ≤
      B * Real.exp (-(rate * (R / 2))) := by
    calc
      _ ≤ Bframe * (Bstate * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left hSize hBframe.le
      _ = (Bframe * Bstate) * Real.exp (-(rate * (R / 2))) := by ring
      _ ≤ B * Real.exp (-(rate * (R / 2))) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  have hStateBound : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
      B * Real.exp (-(rate * (R / 2))) :=
    hSize.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  exact ⟨hBall, hDomain, hRead, hGerm, hSmooth, hStateBound, by simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hFrames.1,
    by simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hFrames.2,
    hInverse, hM, hN, hAbsM, hAbsN, hMDelta.trans hDeltaSize, hNDelta.trans hDeltaSize⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
