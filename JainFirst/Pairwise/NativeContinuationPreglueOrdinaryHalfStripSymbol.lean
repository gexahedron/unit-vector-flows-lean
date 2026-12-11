module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery

/-!
# Small ordinary raw-symbol defects on the complete cutoff half-strips

UNCOMPILED RESEARCH CANDIDATE.

The recovery Q is an input fixed once with its original global readback
and regional first-jet estimate. The two signed suppliers retain that
same Q, ordinary chart C, preglue family T, radius, weight and source
shift. Actual ambient first-jet decay controls the recovered coordinate;
actual global residual decay controls both reader corrections. The full
variable-frame jet is used in each of the two coefficient defects.

The four-term coefficient expressions are functions of a raw jet. No
operator-norm structure on those expressions is assumed here. The
conclusions are the literal inequalities for every jet, uniformly on
the whole ordinary half-strip. Boundary, phase, completed-map and
right-inverse attachments remain separate.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Native.Slice.Block (stripFibreJetField norm_stripFibreJetField_le)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The two actual covariance error factors have one scalar majorant.
This is only real-order arithmetic; no coefficient or inverse premise
is introduced. -/
private theorem ordinaryHalfStrip_errorFactors_le
    {m n jm jn e p B q r : ℝ}
    (hn0 : 0 ≤ n) (hjm0 : 0 ≤ jm) (hjn0 : 0 ≤ jn)
    (he0 : 0 ≤ e) (hp0 : 0 ≤ p)
    (hm : m ≤ B) (hn : n ≤ B) (hjm : jm ≤ B) (hjn : jn ≤ B)
    (he : e ≤ q) (hp : p ≤ r) :
    ((1 + m * n) * p * jm + m * e ≤ B * ((1 + B * B) * r + q)) ∧
      (e * jn + n * (1 + m * n) * p ≤ B * ((1 + B * B) * r + q)) := by
  have hB : 0 ≤ B := hn0.trans hn
  have hq : 0 ≤ q := he0.trans he
  have hr : 0 ≤ r := hp0.trans hp
  have hd : 1 + m * n ≤ 1 + B * B :=
    add_le_add (le_refl _) (mul_le_mul hm hn hn0 hB)
  have hdB : 0 ≤ 1 + B * B := by positivity
  have hdp : (1 + m * n) * p ≤ (1 + B * B) * r :=
    mul_le_mul hd hp hp0 hdB
  have hdpB : 0 ≤ (1 + B * B) * r := mul_nonneg hdB hr
  constructor
  · calc
      _ ≤ ((1 + B * B) * r) * B + B * q :=
        add_le_add (mul_le_mul hdp hjm hjm0 hdpB) (mul_le_mul hm he he0 hB)
      _ = _ := by ring
  · calc
      _ = e * jn + ((1 + m * n) * p) * n := by ring
      _ ≤ q * B + ((1 + B * B) * r) * B :=
        add_le_add (mul_le_mul he hjn hjn0 hq) (mul_le_mul hdp hn hn0 hdpB)
      _ = _ := by ring

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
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

variable
  {P : Floer.StripData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage}
  (u : Floer.Strip P i o) {δ : ℝ}
  (C : CompletedPhysicalSection G φ axes u δ)
  (ρ : ℝ)
  (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) →
    (Dart E → EuclideanSpace ℝ (Fin 2)))
  (hρ : 0 < ρ)
  (hRecover : ∀ (q : ChordInterval × ChordInterval) (y : Dart E → UnitSphere),
    ‖sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E)
      ((MixedStageCompatibleCoreMap.ofStrip G u).map q)‖ < ρ →
    Q (mixedStageCompatibleCoreSpatialFeatures G axes
        (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
      sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E)
        ((MixedStageCompatibleCoreMap.ofStrip G u).map q)) ∈
      ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) C.tube.radius ∧
    mixedStageCompatibleCoreSpatialCompactTube G φ axes
      (MixedStageCompatibleCoreMap.ofStrip G u) C.frame
      (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes
          (MixedStageCompatibleCoreMap.ofStrip G u) C.frame q,
        sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E)
          ((MixedStageCompatibleCoreMap.ofStrip G u).map q))) = y)
  (Brec : ℝ) (hBrec : 0 < Brec)
  (hRecovery : ∀ (shift : ℝ) (e : (ℝ × ℝ) → (Dart E → Vec3)) (z : ℝ × ℝ),
    z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
    let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
    ContDiffAt ℝ ∞ ξ z ∧
      ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brec * (‖e z‖ + ‖fderiv ℝ e z‖))

include hRecover in
/-- Read the original global recovery certificate at its actual source.
This uses the unchanged compact tube and its exact pullback identity. -/
private theorem ordinaryHalfStrip_readback_at
    (centre : C(Square, Pt)) (shift : ℝ) (e : Point → Ambient) (z : Point)
    (hDifference : e z = ι (stripMap centre z) - ι (stripMap u.map (z + (shift, 0))))
    (hsmall : ‖e z‖ < ρ) :
    C.tube.tube (z + (shift, 0), ordinaryRecoveryCoordinates G φ axes u C Q shift e z) =
      stripMap centre z := by
  let q : Square :=
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
  have hy : ‖ι (stripMap centre z) - ι ((core u).map q)‖ < ρ := by
    change ‖ι (stripMap centre z) - ι (stripMap u.map (z + (shift, 0)))‖ < ρ
    rw [← hDifference]
    exact hsmall
  have hRec := hRecover q (stripMap centre z) hy
  change C.tube.tube (z + (shift, 0),
    Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, e z)) =
      stripMap centre z
  rw [hDifference]
  have hPull := C.tube.compactTube_pullback (z + (shift, 0))
    (Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
      ι (stripMap centre z) - ι ((core u).map q)))
  rw [C.compactTube_eq] at hPull
  exact hPull.symm.trans hRec.2

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Floer.ContinuationData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

local instance ordinaryHalfStripJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

include hρ hRecover hBrec hRecovery in
/-- On the entire negative ordinary half-strip, the actual full frame
jets have one uniform bound and both original-centre raw-symbol defects
tend uniformly to zero. The initial recovery is never chosen again. -/
theorem exists_negative_originalOrdinary_halfStrip_symbol_small
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) i.val X}
    {input : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper input i.val}
    (TN : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : TN.start ≤ R,
      let W := TN.frames R hR
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
        (negativeOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
      ∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
        ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
        (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) ∧
        ‖stripFibreJetField M z‖ ≤ B ∧ ‖stripFibreJetField N z‖ ≤ B ∧
        ∀ j : Fibre × Fibre × Fibre,
          (‖spatialCoefficientFirstJet TN.coefficients.principal TN.coefficients.zeroth
                (W.background z) 0 0 (stripFibreJetField M z j) -
              M z (ordinaryFiniteFirstJet G φ axes u C (z + (R, 0)) 0 0 j)‖ ≤ ε * ‖j‖) ∧
          (‖ordinaryFiniteFirstJet G φ axes u C (z + (R, 0)) 0 0
                (stripFibreJetField N z j) -
              N z (spatialCoefficientFirstJet TN.coefficients.principal TN.coefficients.zeroth
                (W.background z) 0 0 j)‖ ≤ ε * ‖j‖) := by
  obtain ⟨rframe, hrframe, Bframe, hBframe, hFrame⟩ :=
    exists_regional_preglue_ordinary_offCentre_readout_bounds G φ axes u TN.coefficients C
      (K := K) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane) (input := input) (output := o.val)
  obtain ⟨rcov, hrcov, Bcov, hBcov, hCov⟩ :=
    exists_originalOrdinary_centreCovariance_bound G φ axes u TN.coefficients C hH
      (K := K) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane) (input := input) (output := o.val)
  obtain ⟨rateA, hrateA, _hgapA, Ba, _hBa, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl TN.preglue_at hRate hcol
  obtain ⟨rateP, hrateP, _hgapP, Bp, _hBp, hResidual⟩ :=
    exists_negative_ambient_residual_global_exp incl TN.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop, ∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
      ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ +
        ‖fderiv ℝ (negativeOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
          Ba * Real.exp (-(rateA * (R / 4))) := by
    filter_upwards [hAmbient] with R hR
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hR.2
  let a : ℝ → ℝ := fun R ↦ Ba * Real.exp (-(rateA * (R / 4)))
  let qbound : ℝ → ℝ := fun R ↦ Brec * a R
  let pbound : ℝ → ℝ := fun R ↦ Bp * Real.exp (-(rateP * (R / 2)))
  let B := 2 * Bframe
  let error : ℝ → ℝ := fun R ↦ Bcov * (B * ((1 + B * B) * pbound R + qbound R))
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrateA)).const_mul Ba
  have hqbound : Tendsto qbound atTop (𝓝 0) := by
    simpa only [qbound, mul_zero] using ha.const_mul Brec
  have hpbound : Tendsto pbound atTop (𝓝 0) := by
    simpa only [pbound, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hhalf.const_mul_atTop hrateP)).const_mul Bp
  have herror : Tendsto error atTop (𝓝 0) := by
    simpa only [error, mul_zero, zero_add] using
      (((hpbound.const_mul (1 + B * B)).add hqbound).const_mul B).const_mul Bcov
  refine ⟨B, by positivity, fun ε hε ↦ ?_⟩
  filter_upwards [hAmbient', hResidual,
    ha.eventually (Iio_mem_nhds (half_pos hρ)),
    hqbound.eventually (Iio_mem_nhds (lt_min hrframe (lt_min hrcov zero_lt_one))),
    herror.eventually (Iio_mem_nhds hε), eventually_ge_atTop (4 : ℝ)]
      with R hAmbientR hResidualR hsmallA hsmallQ hsmallError hRfour
  intro hR
  dsimp only
  intro z hz hSide
  let W := TN.frames R hR
  let e := negativeOrdinaryAmbientDifference coordinates w u ι R
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R e
  let M := ordinaryOffCentreToPreglueReadout G φ axes u TN.coefficients C W R ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u TN.coefficients C W R ξ
  let rphys : Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) incl
    (stripMap (negativeBreakingPreglue coordinates w u R) z)
    (continuationNativeResidual K (negativeBreakingPreglue coordinates w u R) z)
  have he : ContDiffAt ℝ ∞ e z :=
    ambient_translatedDifference_contDiffAt (E := E)
      (negativeBreakingPreglue coordinates w u R) u.map
      (TN.preglue_at.at_length R hR).smooth u.smooth R hz
  have hJet : ‖e z‖ + ‖fderiv ℝ e z‖ ≤ a R := hAmbientR z hz hSide
  have heSmall : ‖e z‖ ≤ ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hsmallA.le
  obtain ⟨hξ, hξBound⟩ := hRecovery R e z hz he heSmall
  have hξJet : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ qbound R :=
    hξBound.trans (mul_le_mul_of_nonneg_left hJet hBrec.le)
  have hξrframe : ‖ξ z‖ ≤ rframe := by
    have hh := (lt_min_iff.mp hsmallQ).1
    linarith only [hξJet, hh, norm_nonneg (fderiv ℝ ξ z)]
  have hξrcov : ‖ξ z‖ ≤ rcov := by
    have hh := (lt_min_iff.mp (lt_min_iff.mp hsmallQ).2).1
    linarith only [hξJet, hh, norm_nonneg (fderiv ℝ ξ z)]
  have hξOne : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ 1 :=
    hξJet.trans (lt_min_iff.mp (lt_min_iff.mp hsmallQ).2).2.le
  obtain ⟨hM, hN, hMb, hNb, _hMd, _hNd⟩ :=
    hFrame (negativeBreakingPreglue coordinates w u R) W R ξ z hz hξ hξrframe
  have hFactor : Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) ≤ B := by
    calc
      _ ≤ Bframe * 2 := mul_le_mul_of_nonneg_left (by linarith only [hξOne]) hBframe.le
      _ = B := by dsimp only [B]; ring
  have hMSize : ‖M z‖ + ‖fderiv ℝ M z‖ ≤ B := hMb.trans hFactor
  have hNSize : ‖N z‖ + ‖fderiv ℝ N z‖ ≤ B := hNb.trans hFactor
  have hMValue : ‖M z‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ M z))).trans hMSize
  have hNValue : ‖N z‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ N z))).trans hNSize
  have hJM : ‖stripFibreJetField M z‖ ≤ B := (norm_stripFibreJetField_le M z).trans hMSize
  have hJN : ‖stripFibreJetField N z‖ ≤ B := (norm_stripFibreJetField_le N z).trans hNSize
  have hPhysicalSmall : ‖e z‖ < ρ := heSmall.trans_lt (half_lt_self hρ)
  have hNear : ∀ᶠ q in 𝓝 z, ‖e q‖ < ρ :=
    he.continuousAt.norm.eventually (Iio_mem_nhds hPhysicalSmall)
  have hGerm : (fun q ↦ C.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
      stripMap (negativeBreakingPreglue coordinates w u R) := by
    filter_upwards [hNear] with q hq
    exact ordinaryHalfStrip_readback_at G φ axes u C ρ Q hRecover
      (negativeBreakingPreglue coordinates w u R) R e q rfl hq
  have hzS : z.1 ∈ Iic (0 : ℝ) := by
    change z.1 ≤ 0
    linarith only [hSide, hRfour]
  have hResidualBound : ‖rphys‖ ≤ pbound R := hResidualR z hz
  have hFactors := ordinaryHalfStrip_errorFactors_le
    (norm_nonneg (N z)) (norm_nonneg (stripFibreJetField M z))
    (norm_nonneg (stripFibreJetField N z))
    (add_nonneg (norm_nonneg (ξ z)) (norm_nonneg (fderiv ℝ ξ z)))
    (norm_nonneg rphys) hMValue hNValue hJM hJN hξJet hResidualBound
  refine ⟨hM, hN, hMSize, hNSize, hJM, hJN, ?_⟩
  intro j
  obtain ⟨hForward, hReverse⟩ := hCov
    (negativeBreakingPreglue coordinates w u R) W R ξ z hz hξ hξrcov
    (Iic 0) hcol.coefficients hzS hGerm j
  constructor
  · apply hForward.trans
    calc
      _ ≤ error R * ‖j‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFactors.1 hBcov.le) (norm_nonneg j)
      _ ≤ ε * ‖j‖ := mul_le_mul_of_nonneg_right hsmallError.le (norm_nonneg j)
  · apply hReverse.trans
    calc
      _ ≤ error R * ‖j‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFactors.2 hBcov.le) (norm_nonneg j)
      _ ≤ ε * ‖j‖ := mul_le_mul_of_nonneg_right hsmallError.le (norm_nonneg j)


include hρ hRecover hBrec hRecovery in
/-- On the entire positive ordinary half-strip, the actual full frame
jets have one uniform bound and both original-centre raw-symbol defects
tend uniformly to zero. The initial recovery is never chosen again. -/
theorem exists_positive_originalOrdinary_halfStrip_symbol_small
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {coordinates : ChordFlowCoordinates (I := Iₛ) (M := Pt) (form := σ)
      P G.vertexConstraint (edgeStage stage) o.val X}
    {output : C(ChordInterval, Pt)} {w : ContinuationStrip K lower upper o.val output}
    (TP : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : TP.start ≤ R,
      let W := TP.frames R hR
      let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
        (positiveOrdinaryAmbientDifference coordinates w u ι R)
      let M := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
      let N := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
      ∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
        ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
        (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B) ∧ (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B) ∧
        ‖stripFibreJetField M z‖ ≤ B ∧ ‖stripFibreJetField N z‖ ≤ B ∧
        ∀ j : Fibre × Fibre × Fibre,
          (‖spatialCoefficientFirstJet TP.coefficients.principal TP.coefficients.zeroth
                (W.background z) 0 0 (stripFibreJetField M z j) -
              M z (ordinaryFiniteFirstJet G φ axes u C (z + (-R, 0)) 0 0 j)‖ ≤ ε * ‖j‖) ∧
          (‖ordinaryFiniteFirstJet G φ axes u C (z + (-R, 0)) 0 0
                (stripFibreJetField N z j) -
              N z (spatialCoefficientFirstJet TP.coefficients.principal TP.coefficients.zeroth
                (W.background z) 0 0 j)‖ ≤ ε * ‖j‖) := by
  obtain ⟨rframe, hrframe, Bframe, hBframe, hFrame⟩ :=
    exists_regional_preglue_ordinary_offCentre_readout_bounds G φ axes u TP.coefficients C
      (K := K) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane) (input := i.val) (output := output)
  obtain ⟨rcov, hrcov, Bcov, hBcov, hCov⟩ :=
    exists_originalOrdinary_centreCovariance_bound G φ axes u TP.coefficients C hH
      (K := K) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane) (input := i.val) (output := output)
  obtain ⟨rateA, hrateA, _hgapA, Ba, _hBa, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl TP.preglue_at hRate hcol
  obtain ⟨rateP, hrateP, _hgapP, Bp, _hBp, hResidual⟩ :=
    exists_positive_ambient_residual_global_exp incl TP.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop, ∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
      ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ +
        ‖fderiv ℝ (positiveOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
          Ba * Real.exp (-(rateA * (R / 4))) := by
    filter_upwards [hAmbient] with R hR
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hR.2
  let a : ℝ → ℝ := fun R ↦ Ba * Real.exp (-(rateA * (R / 4)))
  let qbound : ℝ → ℝ := fun R ↦ Brec * a R
  let pbound : ℝ → ℝ := fun R ↦ Bp * Real.exp (-(rateP * (R / 2)))
  let B := 2 * Bframe
  let error : ℝ → ℝ := fun R ↦ Bcov * (B * ((1 + B * B) * pbound R + qbound R))
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrateA)).const_mul Ba
  have hqbound : Tendsto qbound atTop (𝓝 0) := by
    simpa only [qbound, mul_zero] using ha.const_mul Brec
  have hpbound : Tendsto pbound atTop (𝓝 0) := by
    simpa only [pbound, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hhalf.const_mul_atTop hrateP)).const_mul Bp
  have herror : Tendsto error atTop (𝓝 0) := by
    simpa only [error, mul_zero, zero_add] using
      (((hpbound.const_mul (1 + B * B)).add hqbound).const_mul B).const_mul Bcov
  refine ⟨B, by positivity, fun ε hε ↦ ?_⟩
  filter_upwards [hAmbient', hResidual,
    ha.eventually (Iio_mem_nhds (half_pos hρ)),
    hqbound.eventually (Iio_mem_nhds (lt_min hrframe (lt_min hrcov zero_lt_one))),
    herror.eventually (Iio_mem_nhds hε), eventually_ge_atTop (4 : ℝ)]
      with R hAmbientR hResidualR hsmallA hsmallQ hsmallError hRfour
  intro hR
  dsimp only
  intro z hz hSide
  let W := TP.frames R hR
  let e := positiveOrdinaryAmbientDifference coordinates w u ι R
  let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R) e
  let M := ordinaryOffCentreToPreglueReadout G φ axes u TP.coefficients C W (-R) ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u TP.coefficients C W (-R) ξ
  let rphys : Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) incl
    (stripMap (positiveBreakingPreglue coordinates w u R) z)
    (continuationNativeResidual K (positiveBreakingPreglue coordinates w u R) z)
  have he : ContDiffAt ℝ ∞ e z := by
    change ContDiffAt ℝ ∞ (fun q : Point ↦
      ι (stripMap (positiveBreakingPreglue coordinates w u R) q) -
        ι (stripMap u.map (q - (R, 0)))) z
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      ambient_translatedDifference_contDiffAt (E := E)
        (positiveBreakingPreglue coordinates w u R) u.map
        (TP.preglue_at.at_length R hR).smooth u.smooth (-R) hz
  have hJet : ‖e z‖ + ‖fderiv ℝ e z‖ ≤ a R := hAmbientR z hz hSide
  have heSmall : ‖e z‖ ≤ ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hsmallA.le
  obtain ⟨hξ, hξBound⟩ := hRecovery (-R) e z hz he heSmall
  have hξJet : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ qbound R :=
    hξBound.trans (mul_le_mul_of_nonneg_left hJet hBrec.le)
  have hξrframe : ‖ξ z‖ ≤ rframe := by
    have hh := (lt_min_iff.mp hsmallQ).1
    linarith only [hξJet, hh, norm_nonneg (fderiv ℝ ξ z)]
  have hξrcov : ‖ξ z‖ ≤ rcov := by
    have hh := (lt_min_iff.mp (lt_min_iff.mp hsmallQ).2).1
    linarith only [hξJet, hh, norm_nonneg (fderiv ℝ ξ z)]
  have hξOne : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ 1 :=
    hξJet.trans (lt_min_iff.mp (lt_min_iff.mp hsmallQ).2).2.le
  obtain ⟨hM, hN, hMb, hNb, _hMd, _hNd⟩ :=
    hFrame (positiveBreakingPreglue coordinates w u R) W (-R) ξ z hz hξ hξrframe
  have hFactor : Bframe * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) ≤ B := by
    calc
      _ ≤ Bframe * 2 := mul_le_mul_of_nonneg_left (by linarith only [hξOne]) hBframe.le
      _ = B := by dsimp only [B]; ring
  have hMSize : ‖M z‖ + ‖fderiv ℝ M z‖ ≤ B := hMb.trans hFactor
  have hNSize : ‖N z‖ + ‖fderiv ℝ N z‖ ≤ B := hNb.trans hFactor
  have hMValue : ‖M z‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ M z))).trans hMSize
  have hNValue : ‖N z‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ N z))).trans hNSize
  have hJM : ‖stripFibreJetField M z‖ ≤ B := (norm_stripFibreJetField_le M z).trans hMSize
  have hJN : ‖stripFibreJetField N z‖ ≤ B := (norm_stripFibreJetField_le N z).trans hNSize
  have hPhysicalSmall : ‖e z‖ < ρ := heSmall.trans_lt (half_lt_self hρ)
  have hNear : ∀ᶠ q in 𝓝 z, ‖e q‖ < ρ :=
    he.continuousAt.norm.eventually (Iio_mem_nhds hPhysicalSmall)
  have hGerm : (fun q ↦ C.tube.tube (q + (-R, 0), ξ q)) =ᶠ[𝓝 z]
      stripMap (positiveBreakingPreglue coordinates w u R) := by
    filter_upwards [hNear] with q hq
    have hDifference : e q =
        ι (stripMap (positiveBreakingPreglue coordinates w u R) q) -
          ι (stripMap u.map (q + (-R, 0))) := by
      change ι (stripMap (positiveBreakingPreglue coordinates w u R) q) -
          ι (stripMap u.map (q - (R, 0))) = _
      simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero]
    exact ordinaryHalfStrip_readback_at G φ axes u C ρ Q hRecover
      (positiveBreakingPreglue coordinates w u R) (-R) e q hDifference hq
  have hzS : z.1 ∈ Ici (1 : ℝ) := by
    change 1 ≤ z.1
    linarith only [hSide, hRfour]
  have hResidualBound : ‖rphys‖ ≤ pbound R := hResidualR z hz
  have hFactors := ordinaryHalfStrip_errorFactors_le
    (norm_nonneg (N z)) (norm_nonneg (stripFibreJetField M z))
    (norm_nonneg (stripFibreJetField N z))
    (add_nonneg (norm_nonneg (ξ z)) (norm_nonneg (fderiv ℝ ξ z)))
    (norm_nonneg rphys) hMValue hNValue hJM hJN hξJet hResidualBound
  refine ⟨hM, hN, hMSize, hNSize, hJM, hJN, ?_⟩
  intro j
  obtain ⟨hForward, hReverse⟩ := hCov
    (positiveBreakingPreglue coordinates w u R) W (-R) ξ z hz hξ hξrcov
    (Ici 1) hcol.coefficients hzS hGerm j
  constructor
  · apply hForward.trans
    calc
      _ ≤ error R * ‖j‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFactors.1 hBcov.le) (norm_nonneg j)
      _ ≤ ε * ‖j‖ := mul_le_mul_of_nonneg_right hsmallError.le (norm_nonneg j)
  · apply hReverse.trans
    calc
      _ ≤ error R * ‖j‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFactors.2 hBcov.le) (norm_nonneg j)
      _ ≤ ε * ‖j‖ := mul_le_mul_of_nonneg_right hsmallError.le (norm_nonneg j)

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
