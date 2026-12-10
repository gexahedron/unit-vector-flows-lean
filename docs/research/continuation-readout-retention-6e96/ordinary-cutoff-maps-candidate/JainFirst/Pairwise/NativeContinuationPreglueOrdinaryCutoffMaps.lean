module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
public import JainFirst.Native.StripAnalysis.StripFibreCutoffUniform
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Completed ordinary cutoff maps for the same initial recovery

UNCOMPILED RESEARCH CANDIDATE. The original C, Q, T, weight, frames and
cutoff formulas remain fixed. Original ambient first-jet decay and the
retained regional estimate of Q derive uniform bounds for the literal
off-centre readout fields on the whole ordinary half-strip. Production
cutoff calculus then constructs actual StripFibreMap values, with their
full source-jet transport and both boundary-plane maps.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingTraces
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Assemble the two actual completed maps after the local geometric and
analytic facts have been proved. The full source-map norm follows from
the actual three-slot stripFibreJetField, including frame derivatives. -/
private theorem ordinaryCutoffPair_of_local_frames
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P Q : Bool → ℝ → Submodule ℝ X) (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (M N : (ℝ × ℝ) → X →L[ℝ] X)
    (hM : ContDiffOn ℝ ∞ M (O ∩ Floer.closedStrip))
    (hN : ContDiffOn ℝ ∞ N (O ∩ Floer.closedStrip))
    (hMP : ∀ s, ((s, 0) ∈ O → MapsTo (M (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ O → MapsTo (M (s, 1)) (P true s) (Q true s)))
    (hNP : ∀ s, ((s, 0) ∈ O → MapsTo (N (s, 0)) (Q false s) (P false s)) ∧
      ((s, 1) ∈ O → MapsTo (N (s, 1)) (Q true s) (P true s)))
    (g χ : (ℝ × ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hχ : ContDiff ℝ ∞ χ)
    (hgO : tsupport g ⊆ O) (hχO : tsupport χ ⊆ O)
    (B k K : ℝ) (hB : 0 ≤ B) (hk : 0 ≤ k) (hkK : k ≤ K)
    (hgB : ∀ z ∈ Floer.openStrip, |g z| ≤ 1)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hgD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ g z‖ ≤ k)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ k)
    (hSize : ∀ z ∈ O ∩ Floer.openStrip,
      (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B))
    (hInverse : ∀ z ∈ O ∩ Floer.closedStrip, ∀ v : X, M z (N z v) = v)
    (hGuard : ∀ z, g z * χ z = χ z) (δ : ℝ) :
    ∃ A : StripFibreMap P Q, ∃ D : StripFibreMap Q P,
      A.toFun = (fun z ↦ g z • M z) ∧ D.toFun = (fun z ↦ χ z • N z) ∧
      (∀ z ∈ Floer.openStrip,
        ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
        ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
      ‖A.sourceMap δ 4‖ ≤ B * (2 + K) ∧ ‖D.sourceMap δ 4‖ ≤ B * (2 + K) ∧
      ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
      ∀ z ∈ Floer.closedStrip, ∀ v : X, A.toFun z (D.toFun z v) = χ z • v := by
  have hMB (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖M z‖ ≤ B := by
    linarith only [(hSize z hz).1, norm_nonneg (fderiv ℝ M z)]
  have hMD (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖fderiv ℝ M z‖ ≤ B := by
    linarith only [(hSize z hz).1, norm_nonneg (M z)]
  have hNB (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖N z‖ ≤ B := by
    linarith only [(hSize z hz).2, norm_nonneg (fderiv ℝ N z)]
  have hND (z) (hz : z ∈ O ∩ Floer.openStrip) : ‖fderiv ℝ N z‖ ≤ B := by
    linarith only [(hSize z hz).2, norm_nonneg (N z)]
  obtain ⟨A, hA, hAsize⟩ := exists_stripFibreMap_cutoff_uniform P Q hO g hg hgO
    M hM hMP hB hB hk hgB hgD hMB hMD
  obtain ⟨D, hD, hDsize⟩ := exists_stripFibreMap_cutoff_uniform Q P hO χ hχ hχO
    N hN hNP hB hB hk hχB hχD hNB hND
  have hAsum (z) (hz : z ∈ Floer.openStrip) :
      ‖A.toFun z‖ + ‖fderiv ℝ A.toFun z‖ ≤ B * (2 + k) := by
    calc
      _ ≤ B + (B + k * B) := add_le_add (hAsize z hz).1 (hAsize z hz).2
      _ = _ := by ring
  have hDsum (z) (hz : z ∈ Floer.openStrip) :
      ‖D.toFun z‖ + ‖fderiv ℝ D.toFun z‖ ≤ B * (2 + k) := by
    calc
      _ ≤ B + (B + k * B) := add_le_add (hDsize z hz).1 (hDsize z hz).2
      _ = _ := by ring
  have hBK : B * (2 + k) ≤ B * (2 + K) :=
    mul_le_mul_of_nonneg_left (by linarith only [hkK]) hB
  refine ⟨A, D, hA, hD, ?_,
    (A.norm_sourceMap_le δ 4 (by positivity) hAsum).trans hBK,
    (D.norm_sourceMap_le δ 4 (by positivity) hDsum).trans hBK,
    A.norm_targetMap_le 4 hB (fun z hz ↦ (hAsize z hz).1),
    D.norm_targetMap_le 4 hB (fun z hz ↦ (hDsize z hz).1), ?_⟩
  · intro z hz
    exact ⟨(hAsize z hz).1, (hAsize z hz).2, (hDsize z hz).1, (hDsize z hz).2⟩
  · intro z hz v
    rw [hA, hD]
    change g z • M z (χ z • N z v) = χ z • v
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul, map_zero, smul_zero]
    · have hzO : z ∈ O := hχO (subset_closure hχz)
      rw [map_smul, hInverse z ⟨hzO, hz⟩ v, smul_smul, hGuard z]

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance ordinaryCutoffJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : Floer.StripData (I := Iₛ) (M := Pt) σ} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  {K : ContinuationData (I := Iₛ) (M := Pt) σ}
  {lower upper : ChordInterval → Set Pt}
  {lowerBrane upperBrane : ChordInterval → BraneData Iₛ Pt}

/-- Smoothness of the actual ambient difference, including the original
preglue centre. It is derived from the retained tube and original u. -/
private theorem ordinaryCutoff_actualAmbient_contDiffAt
    (A : FixedCoefficients incl F) {input output : C(ChordInterval, Pt)}
    {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) :
    ContDiffAt ℝ ∞ (fun q : Point ↦
      ι (stripMap centre q) - ι (stripMap u.map (q + (shift, 0)))) z := by
  have hCentre : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap centre) Floer.closedStrip := by
    rw [← W.centre_map]
    exact W.tube.map_smooth_on_core W.tube.zero_mem_core
  have hPre : ContDiffOn ℝ ∞ (ι ∘ stripMap centre) Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hCentre).contDiffOn
  have hOrd : ContDiffOn ℝ ∞ (ι ∘ stripMap u.map) Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) : q + (shift, 0) ∈ Floer.closedStrip := by
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  simpa only [Function.comp_def] using
    (hPre.sub (hOrd.comp (contDiff_id.add contDiff_const).contDiffOn hShift)).contDiffAt
      (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hz)

variable (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ) (U : Set Features) (Q : Features × Ambient → Fibre)
  (hρ : 0 < ρ) (hU : IsOpen U)
  (hKU : range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame) ⊆ U)
  (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
  (hRecover : ∀ (q : Square) (y : Pt),
    ‖ι y - ι ((core u).map q)‖ < ρ →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
      ι y - ι ((core u).map q)) ∈ ball (0 : Fibre) C.tube.radius ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame
      (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
        ι y - ι ((core u).map q))) = y)
  (Brec : ℝ) (hBrec : 0 < Brec)
  (hRecovery : ∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
    z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
    ContDiffAt ℝ ∞ ξ z ∧
      ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brec * (‖e z‖ + ‖fderiv ℝ e z‖))
  (ε : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ)
  (hTrace : ∀ (side : Bool) (s : ℝ) (y : Pt),
    y ∈ (mixedStageBoundaryBrane G φ stage side).support →
    let q : Square := (stripParameter s, if side then chordFinish else chordStart)
    ‖ι y - ι ((core u).map q)‖ < ε →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
      ι y - ι ((core u).map q)) ∈ C.planes side s)

include hρ hU hKU hQ hRecover hBrec hRecovery hε hερ hTrace in
/-- The original initial recovery gives actual completed ordinary guard
and reverse cutoff maps for negative breaking. One constant is fixed
before every admissible neck, and both value and full derivative bounds
are derived on the complete ordinary cutoff support. -/
theorem exists_negative_originalOrdinary_cutoff_maps
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper input i.val}
    (TN : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BN : BreakingBoundaryTraces TN.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : BN.start ≤ R,
      let W := TN.frames R (BN.start_le.trans hR)
      let ordinaryPlanes := fun side s ↦ C.planes side (s + R)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
      let k := 64 * cutoffDerivativeBound / R
      ∃ A : StripFibreMap ordinaryPlanes W.planes, ∃ D : StripFibreMap W.planes ordinaryPlanes,
        A.toFun = (fun z ↦ negativeOrdinaryGuard R z.1 • M z) ∧
        D.toFun = (fun z ↦ negativeWeight R z.1 • N z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
          ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
        ‖A.sourceMap δ 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖D.sourceMap δ 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
          A.toFun z (D.toFun z v) = negativeWeight R z.1 • v := by
  obtain ⟨r, hr, Bframe, hBframe, hFrame⟩ :=
    exists_regional_preglue_ordinary_offCentre_readout_bounds G φ axes u TN.coefficients C
  obtain ⟨rate, hrate, _hgap, Bambient, _hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl TN.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop,
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
        ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
          Bambient * Real.exp (-(rate * (R / 4)))) ∧
      (∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
        ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ +
          ‖fderiv ℝ (negativeOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
            Bambient * Real.exp (-(rate * (R / 4)))) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hAmbient
  have hPlanes := eventually_negative_originalOrdinary_boundary_readout_maps
    G φ axes u C ρ U Q hU hKU hQ hRecover ε hερ hTrace TN BN hRate hcol hε
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  have hexpQ : Tendsto (fun R : ℝ ↦ Brec * (Bambient * Real.exp (-(rate * (R / 4)))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul Brec
  let B := 2 * Bframe
  refine ⟨B, by positivity, ?_⟩
  filter_upwards [hAmbient', hPlanes,
    hexp.eventually (Iio_mem_nhds (half_pos hρ)),
    hexpQ.eventually (Iio_mem_nhds (lt_min hr zero_lt_one)),
    eventually_ge_atTop (64 : ℝ)] with R hAmbientR hPlanesR hsmall hsmallQ hR64
  intro hR
  let W := TN.frames R (BN.start_le.trans hR)
  let e := negativeOrdinaryAmbientDifference coordinates w u ι R
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R e
  let M := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
  let O : Set Point := {z | z.1 < -R / 4}
  let ordinaryPlanes := fun side s ↦ C.planes side (s + R)
  let g : Point → ℝ := fun z ↦ negativeOrdinaryGuard R z.1
  let χ : Point → ℝ := fun z ↦ negativeWeight R z.1
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith
  have hO : IsOpen O := isOpen_Iio.preimage continuous_fst
  have hHalf (z : Point) (hz : z ∈ O) : z.1 ≤ -(R / 4) := by
    change z.1 < -R / 4 at hz
    linarith
  obtain ⟨_hΩ, _hξOn, hMOn, hNOn, _hRead, hInverse, _hJetInverse⟩ :=
    originalOrdinary_recovery_readout_local G φ axes u TN.coefficients C W
      ρ U Q hKU hQ hRecover R
  have hOsmall : O ∩ Floer.closedStrip ⊆ {z : Point | ‖e z‖ < ρ} ∩ Floer.closedStrip := by
    intro z hz
    exact ⟨(hAmbientR.1 z hz.2 (hHalf z hz.1)).trans_lt
      (hsmall.trans (half_lt_self hρ)), hz.2⟩
  have hM : ContDiffOn ℝ ∞ M (O ∩ Floer.closedStrip) := hMOn.mono hOsmall
  have hN : ContDiffOn ℝ ∞ N (O ∩ Floer.closedStrip) := hNOn.mono hOsmall
  have hSize (z : Point) (hz : z ∈ O ∩ Floer.openStrip) :
      (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) := by
    have he : ContDiffAt ℝ ∞ e z :=
      ordinaryCutoff_actualAmbient_contDiffAt G u TN.coefficients W R hz.2
    have hJet := hAmbientR.2 z hz.2 (hHalf z hz.1)
    have heSmall : ‖e z‖ ≤ ρ / 2 := by
      have heValue := hAmbientR.1 z (Ioo_subset_Icc_self hz.2) (hHalf z hz.1)
      exact heValue.trans hsmall.le
    obtain ⟨hξ, hξBound⟩ := hRecovery R e z hz.2 he heSmall
    have hξJet : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
        Brec * (Bambient * Real.exp (-(rate * (R / 4)))) :=
      hξBound.trans (mul_le_mul_of_nonneg_left hJet hBrec.le)
    have hξr : ‖ξ z‖ ≤ r := by
      have hrBound := (lt_min_iff.mp hsmallQ).1
      linarith only [hξJet, hrBound, norm_nonneg (fderiv ℝ ξ z)]
    have hξOne : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ 1 :=
      hξJet.trans (lt_min_iff.mp hsmallQ).2.le
    obtain ⟨_hMs, _hNs, hMb, hNb, _hMd, _hNd⟩ :=
      hFrame (negativeBreakingPreglue coordinates w u R) W R ξ z hz.2 hξ hξr
    have hFactor : Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) ≤ B := by
      calc
        _ ≤ Bframe * 2 := mul_le_mul_of_nonneg_left (by linarith only [hξOne]) hBframe.le
        _ = B := by dsimp only [B]; ring
    exact ⟨hMb.trans hFactor, hNb.trans hFactor⟩
  have hEdge (side : Bool) (s : ℝ) (hs : s < -R / 4) :
      MapsTo (M (s, if side then 1 else 0)) (ordinaryPlanes side s) (W.planes side s) ∧
      MapsTo (N (s, if side then 1 else 0)) (W.planes side s) (ordinaryPlanes side s) :=
    hPlanesR hR side s (by linarith)
  have hMP : ∀ s, ((s, 0) ∈ O →
      MapsTo (M (s, 0)) (ordinaryPlanes false s) (W.planes false s)) ∧
      ((s, 1) ∈ O → MapsTo (M (s, 1)) (ordinaryPlanes true s) (W.planes true s)) :=
    fun s ↦ ⟨fun hs ↦ (hEdge false s hs).1, fun hs ↦ (hEdge true s hs).1⟩
  have hNP : ∀ s, ((s, 0) ∈ O →
      MapsTo (N (s, 0)) (W.planes false s) (ordinaryPlanes false s)) ∧
      ((s, 1) ∈ O → MapsTo (N (s, 1)) (W.planes true s) (ordinaryPlanes true s)) :=
    fun s ↦ ⟨fun hs ↦ (hEdge false s hs).2, fun hs ↦ (hEdge true s hs).2⟩
  obtain ⟨hχO, _hcO, hgO, _hgcO⟩ := negative_strip_support_domains hR64
  obtain ⟨hχc, _hcc, hgc, _hgcc⟩ := contDiff_negative R
  have hg : ContDiff ℝ ∞ g := contDiff_longitudinal _ hgc
  have hχ : ContDiff ℝ ∞ χ := contDiff_longitudinal _ hχc
  have hgB (z : Point) (_hz : z ∈ Floer.openStrip) : |g z| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R z.1).2.2.1.1]
    exact (negative_mem_Icc R z.1).2.2.1.2
  have hχB (z : Point) (_hz : z ∈ Floer.openStrip) : |χ z| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R z.1).1.1]
    exact (negative_mem_Icc R z.1).1.2
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hkD : k ≤ cutoffDerivativeBound := by
    apply (div_le_iff₀ hRpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hR64 cutoffDerivativeBound_nonneg]
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64) cutoffDerivativeBound_nonneg) hRpos.le
  have hgD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ g z‖ ≤ k :=
    norm_fderiv_longitudinal_le _ hgc (fun s ↦ (abs_deriv_negative_le hRpos s).2.2.1) z
  have hχD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ χ z‖ ≤ k :=
    (norm_fderiv_longitudinal_le _ hχc (fun s ↦ (abs_deriv_negative_le hRpos s).1) z).trans hSmallCut
  have hInv (z : Point) (hz : z ∈ O ∩ Floer.closedStrip) (v : Fibre) :
      M z (N z v) = v := (hInverse z (hOsmall hz)).2 v
  have hGuard (z : Point) : g z * χ z = χ z := (negative_guard_products hRpos z.1).1
  exact ordinaryCutoffPair_of_local_frames ordinaryPlanes W.planes O hO M N hM hN hMP hNP
    g χ hg hχ hgO hχO B k cutoffDerivativeBound (by positivity) hk hkD
    hgB hχB hgD hχD hSize hInv hGuard δ

include hρ hU hKU hQ hRecover hBrec hRecovery hε hερ hTrace in
/-- The original initial recovery gives actual completed ordinary guard
and reverse cutoff maps for positive breaking, using the literal source
shift −R. One constant is fixed before every admissible neck, and both value and full derivative bounds
are derived on the complete ordinary cutoff support. -/
theorem exists_positive_originalOrdinary_cutoff_maps
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper o.val output}
    (TP : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (BP : BreakingBoundaryTraces TP.toBreakingFrameFamily)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : BP.start ≤ R,
      let W := TP.frames R (BP.start_le.trans hR)
      let ordinaryPlanes := fun side s ↦ C.planes side (s - R)
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
      let k := 64 * cutoffDerivativeBound / R
      ∃ A : StripFibreMap ordinaryPlanes W.planes, ∃ D : StripFibreMap W.planes ordinaryPlanes,
        A.toFun = (fun z ↦ positiveOrdinaryGuard R z.1 • M z) ∧
        D.toFun = (fun z ↦ positiveWeight R z.1 • N z) ∧
        (∀ z ∈ Floer.openStrip,
          ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
          ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
        ‖A.sourceMap δ 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖D.sourceMap δ 4‖ ≤ B * (2 + cutoffDerivativeBound) ∧
        ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
        ∀ z ∈ Floer.closedStrip, ∀ v : Fibre,
          A.toFun z (D.toFun z v) = positiveWeight R z.1 • v := by
  obtain ⟨r, hr, Bframe, hBframe, hFrame⟩ :=
    exists_regional_preglue_ordinary_offCentre_readout_bounds G φ axes u TP.coefficients C
  obtain ⟨rate, hrate, _hgap, Bambient, _hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl TP.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop,
      (∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
        ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
          Bambient * Real.exp (-(rate * (R / 4)))) ∧
      (∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
        ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ +
          ‖fderiv ℝ (positiveOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
            Bambient * Real.exp (-(rate * (R / 4)))) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hAmbient
  have hPlanes := eventually_positive_originalOrdinary_boundary_readout_maps
    G φ axes u C ρ U Q hU hKU hQ hRecover ε hερ hTrace TP BP hRate hcol hε
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  have hexpQ : Tendsto (fun R : ℝ ↦ Brec * (Bambient * Real.exp (-(rate * (R / 4)))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul Brec
  let B := 2 * Bframe
  refine ⟨B, by positivity, ?_⟩
  filter_upwards [hAmbient', hPlanes,
    hexp.eventually (Iio_mem_nhds (half_pos hρ)),
    hexpQ.eventually (Iio_mem_nhds (lt_min hr zero_lt_one)),
    eventually_ge_atTop (64 : ℝ)] with R hAmbientR hPlanesR hsmall hsmallQ hR64
  intro hR
  let W := TP.frames R (BP.start_le.trans hR)
  let e := positiveOrdinaryAmbientDifference coordinates w u ι R
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R) e
  let M := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
  let O : Set Point := {z | R / 4 < z.1}
  let ordinaryPlanes := fun side s ↦ C.planes side (s - R)
  let g : Point → ℝ := fun z ↦ positiveOrdinaryGuard R z.1
  let χ : Point → ℝ := fun z ↦ positiveWeight R z.1
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith
  have hO : IsOpen O := isOpen_Ioi.preimage continuous_fst
  have hHalf (z : Point) (hz : z ∈ O) : R / 4 ≤ z.1 := by
    change R / 4 < z.1 at hz
    linarith
  obtain ⟨_hΩ, _hξOn, hMOn, hNOn, _hRead, hInverse, _hJetInverse⟩ :=
    originalOrdinary_recovery_readout_local G φ axes u TP.coefficients C W
      ρ U Q hKU hQ hRecover (-R)
  have hOsmall : O ∩ Floer.closedStrip ⊆ {z : Point | ‖e z‖ < ρ} ∩ Floer.closedStrip := by
    intro z hz
    exact ⟨(hAmbientR.1 z hz.2 (hHalf z hz.1)).trans_lt
      (hsmall.trans (half_lt_self hρ)), hz.2⟩
  have hMOn' : ContDiffOn ℝ ∞ M ({z : Point | ‖e z‖ < ρ} ∩ Floer.closedStrip) := by
    simpa only [M, ξ, e, positiveOrdinaryAmbientDifference,
      sub_eq_add_neg, Prod.neg_mk, neg_zero] using hMOn
  have hNOn' : ContDiffOn ℝ ∞ N ({z : Point | ‖e z‖ < ρ} ∩ Floer.closedStrip) := by
    simpa only [N, ξ, e, positiveOrdinaryAmbientDifference,
      sub_eq_add_neg, Prod.neg_mk, neg_zero] using hNOn
  have hInverse' : ∀ z ∈ {z : Point | ‖e z‖ < ρ} ∩ Floer.closedStrip,
      LeftInverse (N z) (M z) ∧ LeftInverse (M z) (N z) := by
    simpa only [M, N, ξ, e, positiveOrdinaryAmbientDifference,
      sub_eq_add_neg, Prod.neg_mk, neg_zero] using hInverse
  have hM : ContDiffOn ℝ ∞ M (O ∩ Floer.closedStrip) := hMOn'.mono hOsmall
  have hN : ContDiffOn ℝ ∞ N (O ∩ Floer.closedStrip) := hNOn'.mono hOsmall
  have hSize (z : Point) (hz : z ∈ O ∩ Floer.openStrip) :
      (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) := by
    have he : ContDiffAt ℝ ∞ e z := by
      simpa only [e, positiveOrdinaryAmbientDifference,
        sub_eq_add_neg, Prod.neg_mk, neg_zero] using
        ordinaryCutoff_actualAmbient_contDiffAt G u TP.coefficients W (-R) hz.2
    have hJet := hAmbientR.2 z hz.2 (hHalf z hz.1)
    have heSmall : ‖e z‖ ≤ ρ / 2 := by
      have heValue := hAmbientR.1 z (Ioo_subset_Icc_self hz.2) (hHalf z hz.1)
      exact heValue.trans hsmall.le
    obtain ⟨hξ, hξBound⟩ := hRecovery (-R) e z hz.2 he heSmall
    have hξJet : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
        Brec * (Bambient * Real.exp (-(rate * (R / 4)))) :=
      hξBound.trans (mul_le_mul_of_nonneg_left hJet hBrec.le)
    have hξr : ‖ξ z‖ ≤ r := by
      have hrBound := (lt_min_iff.mp hsmallQ).1
      linarith only [hξJet, hrBound, norm_nonneg (fderiv ℝ ξ z)]
    have hξOne : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ 1 :=
      hξJet.trans (lt_min_iff.mp hsmallQ).2.le
    obtain ⟨_hMs, _hNs, hMb, hNb, _hMd, _hNd⟩ :=
      hFrame (positiveBreakingPreglue coordinates w u R) W (-R) ξ z hz.2 hξ hξr
    have hFactor : Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) ≤ B := by
      calc
        _ ≤ Bframe * 2 := mul_le_mul_of_nonneg_left (by linarith only [hξOne]) hBframe.le
        _ = B := by dsimp only [B]; ring
    exact ⟨hMb.trans hFactor, hNb.trans hFactor⟩
  have hEdge (side : Bool) (s : ℝ) (hs : R / 4 < s) :
      MapsTo (M (s, if side then 1 else 0)) (ordinaryPlanes side s) (W.planes side s) ∧
      MapsTo (N (s, if side then 1 else 0)) (W.planes side s) (ordinaryPlanes side s) :=
    hPlanesR hR side s (by linarith)
  have hMP : ∀ s, ((s, 0) ∈ O →
      MapsTo (M (s, 0)) (ordinaryPlanes false s) (W.planes false s)) ∧
      ((s, 1) ∈ O → MapsTo (M (s, 1)) (ordinaryPlanes true s) (W.planes true s)) :=
    fun s ↦ ⟨fun hs ↦ (hEdge false s hs).1, fun hs ↦ (hEdge true s hs).1⟩
  have hNP : ∀ s, ((s, 0) ∈ O →
      MapsTo (N (s, 0)) (W.planes false s) (ordinaryPlanes false s)) ∧
      ((s, 1) ∈ O → MapsTo (N (s, 1)) (W.planes true s) (ordinaryPlanes true s)) :=
    fun s ↦ ⟨fun hs ↦ (hEdge false s hs).2, fun hs ↦ (hEdge true s hs).2⟩
  obtain ⟨hχO, _hcO, hgO, _hgcO⟩ := positive_strip_support_domains hR64
  obtain ⟨hχc, _hcc, hgc, _hgcc⟩ := contDiff_positive R
  have hg : ContDiff ℝ ∞ g := contDiff_longitudinal _ hgc
  have hχ : ContDiff ℝ ∞ χ := contDiff_longitudinal _ hχc
  have hgB (z : Point) (_hz : z ∈ Floer.openStrip) : |g z| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R z.1).2.2.1.1]
    exact (positive_mem_Icc R z.1).2.2.1.2
  have hχB (z : Point) (_hz : z ∈ Floer.openStrip) : |χ z| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R z.1).1.1]
    exact (positive_mem_Icc R z.1).1.2
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  have hkD : k ≤ cutoffDerivativeBound := by
    apply (div_le_iff₀ hRpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hR64 cutoffDerivativeBound_nonneg]
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64) cutoffDerivativeBound_nonneg) hRpos.le
  have hgD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ g z‖ ≤ k :=
    norm_fderiv_longitudinal_le _ hgc (fun s ↦ (abs_deriv_positive_le hRpos s).2.2.1) z
  have hχD (z : Point) (_hz : z ∈ Floer.openStrip) : ‖fderiv ℝ χ z‖ ≤ k :=
    (norm_fderiv_longitudinal_le _ hχc (fun s ↦ (abs_deriv_positive_le hRpos s).1) z).trans hSmallCut
  have hInv (z : Point) (hz : z ∈ O ∩ Floer.closedStrip) (v : Fibre) :
      M z (N z v) = v := (hInverse' z (hOsmall hz)).2 v
  have hGuard (z : Point) : g z * χ z = χ z := (positive_guard_products hRpos z.1).1
  exact ordinaryCutoffPair_of_local_frames ordinaryPlanes W.planes O hO M N hM hN hMP hNP
    g χ hg hχ hgO hχO B k cutoffDerivativeBound (by positivity) hk hkD
    hgB hχB hgD hχD hSize hInv hGuard δ

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
