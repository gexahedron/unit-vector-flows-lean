module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreActual
public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact

/-!
# Actual splice covariance with an error decaying at the original weight

UNCOMPILED RESEARCH SOURCE. The same recovery Q and all original tubes,
frames, endpoint data and weight are retained. Constants precede every
admissible neck. The only new threshold enforces the derived compact
estimation condition inside the unchanged ordinary radius.

This is a local full-coefficient estimate on the actual closed-width splice
window, at open-strip points. It does not assert a global completed
conjugacy, boundary extension, translation isometry or right inverse.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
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
local notation "Width" => Icc (0 : ℝ) 1
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance actualCovarianceJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : StripData σ} {stage : Finset E} {δ : ℝ}
  {K : ContinuationData σ}
  {lower upper : ChordInterval → Set Pt}
  {lowerBrane upperBrane : ChordInterval → BraneData Iₛ Pt}

private theorem negative_actualAmbientResidual_exp
    {input : C(ChordInterval, Pt)} {x y : mixedStageChord G P stage}
    {coordinates : ChordFlowCoordinates P G.vertexConstraint (edgeStage stage) x.val X}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 + R / 2| ≤ 1 →
        ‖(show Ambient from mfderiv Iₛ 𝓘(ℝ, Ambient) incl
          (stripMap (negativeBreakingPreglue coordinates w u R) z)
          (continuationNativeResidual K (negativeBreakingPreglue coordinates w u R) z))‖ ≤
          B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := negative_matchedEndJets hRate hcol w u
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets coordinates incl x.property.2.2.1 u.toContinuation hrate hu
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets coordinates incl x.property.2.2.1 w hrate hw
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      coordinates.straight u.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hw' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      coordinates.straight w.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hw, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨B, hB, hphysical⟩ := exists_negative_ambient_residual_exp coordinates w u incl
    T.preglue_at hrate (add_pos hBu hBw) hu' hw'
  exact ⟨rate, hrate, hgap, B, hB, hphysical⟩

private theorem positive_actualAmbientResidual_exp
    {output : C(ChordInterval, Pt)} {x y : mixedStageChord G P stage}
    {coordinates : ChordFlowCoordinates P G.vertexConstraint (edgeStage stage) x.val X}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 - R / 2| ≤ 1 →
        ‖(show Ambient from mfderiv Iₛ 𝓘(ℝ, Ambient) incl
          (stripMap (positiveBreakingPreglue coordinates w u R) z)
          (continuationNativeResidual K (positiveBreakingPreglue coordinates w u R) z))‖ ≤
          B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨rate, hrate, hgap, hw, hu⟩ := positive_matchedEndJets hRate hcol w u
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets coordinates incl x.property.2.2.1 w hrate hw
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets coordinates incl x.property.2.2.1 u.toContinuation hrate hu
  have hw' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      coordinates.straight w.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight w.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hu' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      coordinates.straight u.map (s, t) ∈ coordinates.chart.source ∧
        ‖coordinates.chart (coordinates.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (coordinates.chart ∘ coordinates.straight u.map) Floer.closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hu, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨B, hB, hphysical⟩ := exists_positive_ambient_residual_exp coordinates w u incl
    T.preglue_at hrate (add_pos hBu hBw) hw' hu'
  exact ⟨rate, hrate, hgap, B, hB, hphysical⟩

/-- The actual negative splice has the original frame comparison and a
full four-term coefficient covariance error bounded exponentially at a
rate still strictly above the original weight. The retained Q is chosen
once by the existing recovery theorem and never replaced. -/
theorem exists_negative_actualOrdinary_residualCovariance_exp
    {input : C(ChordInterval, Pt)} {middle outer : mixedStageChord G P stage}
    {coordinates : ChordFlowCoordinates P G.vertexConstraint (edgeStage stage) middle.val X}
    {w : ContinuationStrip K lower upper input middle.val} {u : Strip P middle outer}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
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
            B * Real.exp (-(rate * (R / 2)))) ∧
          ∀ j : Fibre × Fibre × Fibre,
            ‖spatialCoefficientFirstJet T.coefficients.principal T.coefficients.zeroth
                (W.background z) 0 0 j -
              M z (ordinaryFiniteFirstJet G φ axes u C (z + (R, 0))
                (ξ z) (fderiv ℝ ξ z (0, 1)) (stripFibreJetField N z j))‖ ≤
              B * Real.exp (-(rate * (R / 2))) * ‖j‖ := by
  obtain ⟨Q, rateFrame, hRateFrame, hGapFrame, Bframe, hBframe, hFrame⟩ :=
    exists_negative_actualOrdinary_offCentre_frame_bounds G φ axes T C hRate hcol
  obtain ⟨ratePhysical, hRatePhysical, hGapPhysical, Bphysical, hBphysical, hPhysical⟩ :=
    negative_actualAmbientResidual_exp G T hRate hcol
  obtain ⟨r, hr, Breader, hBreader, hReader⟩ :=
    exists_uniform_actualOffCentre_readerCorrection_bound G φ axes u T.coefficients C hH
  let rate := min rateFrame ratePhysical
  have hrate : 0 < rate := lt_min hRateFrame hRatePhysical
  have hgap : δ < rate := lt_min hGapFrame hGapPhysical
  let Berror := Breader * (1 + Bframe ^ 2) * Bphysical
  let B := max Bframe Berror + 1
  have hBerror : 0 < Berror := by dsimp [Berror]; positivity
  have hB : 0 < B := by
    have := hBframe.trans_le (le_max_left Bframe Berror)
    dsimp [B]
    linarith
  have hBframeB : Bframe ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hBerrorB : Berror ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bframe * Real.exp (-(rateFrame * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hRateFrame)).const_mul Bframe
  refine ⟨Q, rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hFrame, hPhysical, hexp.eventually (Iio_mem_nhds hr),
    eventually_ge_atTop (0 : ℝ)] with R hFrameR hPhysicalR hsmall hR0
  intro hR z hz hwindow
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
    (negativeOrdinaryAmbientDifference coordinates w u ι R)
  let W := T.frames R hR
  let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W R ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W R ξ
  obtain ⟨hx, hDomain, hPoint, hGerm, hSmooth, hSize, hMFrame, hNFrame,
    hInverse, hM, hN, hMSize, hNSize, hMDelta, hNDelta⟩ := hFrameR hR z hz hwindow
  have hξSmall : ‖ξ z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  have hExpFrame : Real.exp (-(rateFrame * (R / 2))) ≤ Real.exp (-(rate * (R / 2))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hExpPhysical : Real.exp (-(ratePhysical * (R / 2))) ≤
      Real.exp (-(rate * (R / 2))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hFrameDecay : Bframe * Real.exp (-(rateFrame * (R / 2))) ≤
      B * Real.exp (-(rate * (R / 2))) :=
    mul_le_mul hBframeB hExpFrame (Real.exp_nonneg _) hB.le
  have hGermCentre : (fun q ↦ C.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
      stripMap (negativeBreakingPreglue coordinates w u R) := by
    simpa only [W, (T.frames R hR).centre_map] using hGerm
  have hzS : z.1 ∈ Icc (-(R / 2) - 1) (-(R / 2) + 1) := by
    have h := abs_le.mp hwindow
    constructor <;> linarith [h.1, h.2]
  have hExact := (T.preglue_at.at_length R hR).splice_exact
  have hMn : ‖M z‖ ≤ Bframe := (le_add_of_nonneg_right (norm_nonneg _)).trans hMSize
  have hNn : ‖N z‖ ≤ Bframe := (le_add_of_nonneg_right (norm_nonneg _)).trans hNSize
  have hProduct : ‖M z‖ * ‖N z‖ ≤ Bframe ^ 2 := by
    simpa only [pow_two] using mul_le_mul hMn hNn (norm_nonneg _) hBframe.le
  refine ⟨hx, hDomain, hPoint, hGerm, hSmooth, hSize.trans hFrameDecay,
    hMFrame, hNFrame, hInverse, hM, hN, hMSize.trans hBframeB, hNSize.trans hBframeB,
    hMDelta.trans hFrameDecay, hNDelta.trans hFrameDecay, fun j ↦ ?_⟩
  have hCov := actualOffCentreFirstJet_covariance_with_residual G φ axes u T.coefficients C W
    hH hExact R ξ hz hzS hSmooth hx hGermCentre j
  have hError := hReader (negativeBreakingPreglue coordinates w u R) W R ξ z
    hz hSmooth hx hξSmall (Icc (-(R / 2) - 1) (-(R / 2) + 1)) hExact hzS hGermCentre j
  have hPhysicalPoint := hPhysicalR z hz hwindow
  have hDifference :
      spatialCoefficientFirstJet T.coefficients.principal T.coefficients.zeroth
          (W.background z) 0 0 j -
        M z (ordinaryFiniteFirstJet G φ axes u C (z + (R, 0))
          (ξ z) (fderiv ℝ ξ z (0, 1)) (stripFibreJetField N z j)) =
      preglueAmbientReaderCorrection axes T.coefficients (P := P) W z j.1 -
        M z (ordinaryOffCentreAmbientReaderCorrection G φ axes u C R ξ z (N z j.1)) := by
    rw [hCov]
    abel
  rw [hDifference]
  calc
    _ ≤ Breader * (1 + ‖M z‖ * ‖N z‖) *
        ‖(show Ambient from mfderiv Iₛ 𝓘(ℝ, Ambient) incl
          (stripMap (negativeBreakingPreglue coordinates w u R) z)
          (continuationNativeResidual K (negativeBreakingPreglue coordinates w u R) z))‖ * ‖j‖ := hError
    _ ≤ Breader * (1 + Bframe ^ 2) *
        (Bphysical * Real.exp (-(ratePhysical * (R / 2)))) * ‖j‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg j)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add_left hProduct 1) hBreader.le)
        hPhysicalPoint (norm_nonneg _) (by positivity)
    _ = Berror * Real.exp (-(ratePhysical * (R / 2))) * ‖j‖ := by dsimp [Berror]; ring
    _ ≤ B * Real.exp (-(rate * (R / 2))) * ‖j‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hBerrorB hExpPhysical (Real.exp_nonneg _) hB.le) (norm_nonneg j)

/-- The actual positive splice has the original frame comparison and a
full four-term coefficient covariance error bounded exponentially at a
rate still strictly above the original weight. The retained Q is chosen
once by the existing recovery theorem and never replaced. -/
theorem exists_positive_actualOrdinary_residualCovariance_exp
    {output : C(ChordInterval, Pt)} {middle outer : mixedStageChord G P stage}
    {coordinates : ChordFlowCoordinates P G.vertexConstraint (edgeStage stage) middle.val X}
    {w : ContinuationStrip K lower upper middle.val output} {u : Strip P outer middle}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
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
            (z + ((-R), 0)), ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
          C.tube.tube (z + ((-R), 0), ξ z) = stripMap (W.tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q + ((-R), 0), ξ q)) =ᶠ[𝓝 z] stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(rate * (R / 2)))) ∧
          M z = (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
            (C.tube.tube_frame (z + ((-R), 0)) (ξ z) hx :
              Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
          N z = (C.tube.tube_frame (z + ((-R), 0)) (ξ z) hx :
            Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
              (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
          (∀ v : Fibre, N z (M z v) = v ∧ M z (N z v) = v) ∧
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧
          (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) ∧
          (‖M z - M₀ z‖ + ‖fderiv ℝ M z - fderiv ℝ M₀ z‖ ≤
            B * Real.exp (-(rate * (R / 2)))) ∧
          (‖N z - N₀ z‖ + ‖fderiv ℝ N z - fderiv ℝ N₀ z‖ ≤
            B * Real.exp (-(rate * (R / 2)))) ∧
          ∀ j : Fibre × Fibre × Fibre,
            ‖spatialCoefficientFirstJet T.coefficients.principal T.coefficients.zeroth
                (W.background z) 0 0 j -
              M z (ordinaryFiniteFirstJet G φ axes u C (z + ((-R), 0))
                (ξ z) (fderiv ℝ ξ z (0, 1)) (stripFibreJetField N z j))‖ ≤
              B * Real.exp (-(rate * (R / 2))) * ‖j‖ := by
  obtain ⟨Q, rateFrame, hRateFrame, hGapFrame, Bframe, hBframe, hFrame⟩ :=
    exists_positive_actualOrdinary_offCentre_frame_bounds G φ axes T C hRate hcol
  obtain ⟨ratePhysical, hRatePhysical, hGapPhysical, Bphysical, hBphysical, hPhysical⟩ :=
    positive_actualAmbientResidual_exp G T hRate hcol
  obtain ⟨r, hr, Breader, hBreader, hReader⟩ :=
    exists_uniform_actualOffCentre_readerCorrection_bound G φ axes u T.coefficients C hH
  let rate := min rateFrame ratePhysical
  have hrate : 0 < rate := lt_min hRateFrame hRatePhysical
  have hgap : δ < rate := lt_min hGapFrame hGapPhysical
  let Berror := Breader * (1 + Bframe ^ 2) * Bphysical
  let B := max Bframe Berror + 1
  have hBerror : 0 < Berror := by dsimp [Berror]; positivity
  have hB : 0 < B := by
    have := hBframe.trans_le (le_max_left Bframe Berror)
    dsimp [B]
    linarith
  have hBframeB : Bframe ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hBerrorB : Berror ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bframe * Real.exp (-(rateFrame * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hRateFrame)).const_mul Bframe
  refine ⟨Q, rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hFrame, hPhysical, hexp.eventually (Iio_mem_nhds hr),
    eventually_ge_atTop (0 : ℝ)] with R hFrameR hPhysicalR hsmall hR0
  intro hR z hz hwindow
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
    (positiveOrdinaryAmbientDifference coordinates w u ι R)
  let W := T.frames R hR
  let M := ordinaryOffCentreToPreglueReadout G φ axes u T.coefficients C W (-R) ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u T.coefficients C W (-R) ξ
  obtain ⟨hx, hDomain, hPoint, hGerm, hSmooth, hSize, hMFrame, hNFrame,
    hInverse, hM, hN, hMSize, hNSize, hMDelta, hNDelta⟩ := hFrameR hR z hz hwindow
  simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hDomain hPoint hGerm hMFrame hNFrame
  have hξSmall : ‖ξ z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  have hExpFrame : Real.exp (-(rateFrame * (R / 2))) ≤ Real.exp (-(rate * (R / 2))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hExpPhysical : Real.exp (-(ratePhysical * (R / 2))) ≤
      Real.exp (-(rate * (R / 2))) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hFrameDecay : Bframe * Real.exp (-(rateFrame * (R / 2))) ≤
      B * Real.exp (-(rate * (R / 2))) :=
    mul_le_mul hBframeB hExpFrame (Real.exp_nonneg _) hB.le
  have hGermCentre : (fun q ↦ C.tube.tube (q + ((-R), 0), ξ q)) =ᶠ[𝓝 z]
      stripMap (positiveBreakingPreglue coordinates w u R) := by
    simpa only [W, (T.frames R hR).centre_map] using hGerm
  have hzS : z.1 ∈ Icc (R / 2 - 1) (R / 2 + 1) := by
    have h := abs_le.mp hwindow
    constructor <;> linarith [h.1, h.2]
  have hExact := (T.preglue_at.at_length R hR).splice_exact
  have hMn : ‖M z‖ ≤ Bframe := (le_add_of_nonneg_right (norm_nonneg _)).trans hMSize
  have hNn : ‖N z‖ ≤ Bframe := (le_add_of_nonneg_right (norm_nonneg _)).trans hNSize
  have hProduct : ‖M z‖ * ‖N z‖ ≤ Bframe ^ 2 := by
    simpa only [pow_two] using mul_le_mul hMn hNn (norm_nonneg _) hBframe.le
  refine ⟨hx, hDomain, hPoint, hGerm, hSmooth, hSize.trans hFrameDecay,
    hMFrame, hNFrame, hInverse, hM, hN, hMSize.trans hBframeB, hNSize.trans hBframeB,
    hMDelta.trans hFrameDecay, hNDelta.trans hFrameDecay, fun j ↦ ?_⟩
  have hCov := actualOffCentreFirstJet_covariance_with_residual G φ axes u T.coefficients C W
    hH hExact (-R) ξ hz hzS hSmooth hx hGermCentre j
  have hError := hReader (positiveBreakingPreglue coordinates w u R) W (-R) ξ z
    hz hSmooth hx hξSmall (Icc (R / 2 - 1) (R / 2 + 1)) hExact hzS hGermCentre j
  have hPhysicalPoint := hPhysicalR z hz hwindow
  have hDifference :
      spatialCoefficientFirstJet T.coefficients.principal T.coefficients.zeroth
          (W.background z) 0 0 j -
        M z (ordinaryFiniteFirstJet G φ axes u C (z + ((-R), 0))
          (ξ z) (fderiv ℝ ξ z (0, 1)) (stripFibreJetField N z j)) =
      preglueAmbientReaderCorrection axes T.coefficients (P := P) W z j.1 -
        M z (ordinaryOffCentreAmbientReaderCorrection G φ axes u C (-R) ξ z (N z j.1)) := by
    rw [hCov]
    abel
  rw [hDifference]
  calc
    _ ≤ Breader * (1 + ‖M z‖ * ‖N z‖) *
        ‖(show Ambient from mfderiv Iₛ 𝓘(ℝ, Ambient) incl
          (stripMap (positiveBreakingPreglue coordinates w u R) z)
          (continuationNativeResidual K (positiveBreakingPreglue coordinates w u R) z))‖ * ‖j‖ := hError
    _ ≤ Breader * (1 + Bframe ^ 2) *
        (Bphysical * Real.exp (-(ratePhysical * (R / 2)))) * ‖j‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg j)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add_left hProduct 1) hBreader.le)
        hPhysicalPoint (norm_nonneg _) (by positivity)
    _ = Berror * Real.exp (-(ratePhysical * (R / 2))) * ‖j‖ := by dsimp [Berror]; ring
    _ ≤ B * Real.exp (-(rate * (R / 2))) * ‖j‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hBerrorB hExpPhysical (Real.exp_nonneg _) hB.le) (norm_nonneg j)

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
