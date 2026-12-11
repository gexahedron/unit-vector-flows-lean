module

public import JainFirst.Pairwise.NativeRetainedCompactHalfStripRawError
public import JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient
public import JainFirst.Native.BlockF2FibreFieldBounds

/-!
# The original retained centre coefficient on both endpoint half-strips

The same Q supplied by the signed recovery and covariance theorem is kept.
The recovered noncentral component coefficient is compared with the literal
centre coefficient of the same retained packet P. Both Gram changes and
their full source derivatives are bounded before the neck length. The
forward and reverse errors retain the covariance residual and the
noncentral-to-centre correction.

The two decay scales remain explicit: recovery at a quarter neck and the
actual native residual at a half neck. No Hamiltonian is set to zero, no
tube, weight, radius, phase or correction is replaced, and no weighted
translation isometry is asserted. The centre coefficient is the one
identified with P.linearization by the imported endpoint theorem.

Uncompiled research source. Trace-plane maps, completed cut and patch
operators, smooth-weight densities and the final current-neck parametrix
are separate attachments.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Native.Slice.Block (stripFibreJetField norm_stripFibreJetField_le)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance retainedPacketCentreErrorExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Replacing the recovered coefficient by its centre costs the full
component difference, with both product-rule frame jets retained. -/
private theorem retained_packetCentre_covariance_norm_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dpre Dstate Dcentre : (E × E × E) →L[ℝ] E)
    (M N : E →L[ℝ] E)
    (JM JN : (E × E × E) →L[ℝ] (E × E × E))
    {L a b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hM : ‖M‖ ≤ L) (hJN : ‖JN‖ ≤ L)
    (hForward : ‖Dpre - M.comp (Dstate.comp JN)‖ ≤ a)
    (hReverse : ‖Dstate - N.comp (Dpre.comp JM)‖ ≤ a)
    (hCentre : ‖Dstate - Dcentre‖ ≤ b) :
    ‖Dpre - M.comp (Dcentre.comp JN)‖ ≤ a + L * L * b ∧
      ‖Dcentre - N.comp (Dpre.comp JM)‖ ≤ a + b := by
  have hTransport : ‖M.comp ((Dstate - Dcentre).comp JN)‖ ≤ L * L * b := by
    calc
      _ ≤ ‖M‖ * ‖(Dstate - Dcentre).comp JN‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖M‖ * (‖Dstate - Dcentre‖ * ‖JN‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg M)
      _ ≤ L * (b * L) :=
        mul_le_mul hM (mul_le_mul hCentre hJN (norm_nonneg _) hb)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hL
      _ = L * L * b := by ring
  have hForwardEq :
      Dpre - M.comp (Dcentre.comp JN) =
        (Dpre - M.comp (Dstate.comp JN)) + M.comp ((Dstate - Dcentre).comp JN) := by
    ext j
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hReverseEq :
      Dcentre - N.comp (Dpre.comp JM) =
        (Dstate - N.comp (Dpre.comp JM)) - (Dstate - Dcentre) := by
    ext j
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    abel
  constructor
  · rw [hForwardEq]
    exact (norm_add_le _ _).trans (add_le_add hForward hTransport)
  · rw [hReverseEq]
    exact (norm_sub_le _ _).trans (add_le_add hReverse hCentre)

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Fibre" => Dart Edge → R²

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

local notation "Ambient" => Dart Edge → Vec3
local notation "Features" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

variable {A₀ : StripData (sphereProductForm (Dart Edge))}
  {L₀ L₁ : Set Target}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {middle outer : HamiltonianChord A₀ L₀ L₁}
  {coordinates : ChordFlowCoordinates A₀ L₀ L₁ middle.val V}
  {K : ContinuationData (sphereProductForm (Dart Edge))}
  {lower upper : ChordInterval → Set Target}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart Edge)) Target}

/-- The actual negative half-strip is compared with the same packet's
centre coefficient. Both errors and full Gram first jets have constants
chosen before R, with the two original decay scales left explicit. -/
theorem exists_negative_retainedCompact_packetCentre_halfStrip_error_exp
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    {left : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper left middle.val} {u : Strip A₀ middle outer}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry P.reference) (hPhysical : v.map = u.map)
    (hω : (sphereProductForm (Dart Edge)).IsNondegenerate)
    (hRate : EndpointRateSupplier A₀ L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper A₀ L₀ L₁) :
    ∃ Q : Features × Ambient → Fibre,
      ∃ recoveryRate > (0 : ℝ), δ < recoveryRate ∧
      ∃ Brecovery > (0 : ℝ), ∃ rate > (0 : ℝ), δ < rate ∧
      ∃ L > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
        let W := T.frames R hR
        let ξ := retainedCompactRecoveryCoordinates g Q R
          (negativeOrdinaryAmbientDifference coordinates w u incl R)
        let zero : Point → Fibre := fun _ ↦ 0
        let M := retainedCompactGramChange W.tube P.reference.tube 0 R zero ξ
        let N := retainedCompactGramChange P.reference.tube W.tube R 0 ξ zero
        let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
        let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube R zero z
        ξ z ∈ ball (0 : Fibre) P.reference.tube.radius ∧
          P.reference.tube.tube (z + (R, 0), ξ z) = stripMap (W.tube.map 0) z ∧
          ((fun q ↦ P.reference.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brecovery * Real.exp (-(recoveryRate * (R / 4))) ∧
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          ‖M z‖ + ‖fderiv ℝ M z‖ ≤ L ∧
          ‖N z‖ + ‖fderiv ℝ N z‖ ≤ L ∧
          ‖Dpre - (M z).comp (Dcentre.comp (stripFibreJetField N z))‖ ≤
            B * (Real.exp (-(recoveryRate * (R / 4))) + Real.exp (-(rate * (R / 2)))) ∧
          ‖Dcentre - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤
            B * (Real.exp (-(recoveryRate * (R / 4))) + Real.exp (-(rate * (R / 2)))) := by
  obtain ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery,
      rate, hrate, hgap, Braw, hBraw, hRaw⟩ :=
    exists_negative_retainedCompact_halfStrip_rawError_exp T g hPhysical hω hRate hcol
  obtain ⟨r, hr, _, L, hL, hBounds⟩ :=
    exists_retainedCompact_readout_uniform_bounds P.reference T.coefficients
  obtain ⟨Bc, hBc, hCentre⟩ := exists_retainedCompact_packetCentre_bound P hData
  let Ccentre := Bc * Brecovery
  have hCcentre : 0 < Ccentre := mul_pos hBc hBrecovery
  let B := Braw + (L * L + 1) * Ccentre
  have hB : 0 < B := add_pos_of_pos_of_nonneg hBraw (by positivity)
  have hRawB : Braw ≤ B := le_add_of_nonneg_right (by positivity)
  have hForwardB : L * L * Ccentre ≤ B := by
    calc
      _ ≤ (L * L + 1) * Ccentre :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hCcentre.le
      _ ≤ B := le_add_of_nonneg_left hBraw.le
  have hReverseB : Ccentre ≤ B := by
    calc
      _ = 1 * Ccentre := (one_mul Ccentre).symm
      _ ≤ (L * L + 1) * Ccentre :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_self_nonneg L)) hCcentre.le
      _ ≤ B := le_add_of_nonneg_left hBraw.le
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hSmall : ∀ᶠ R : ℝ in atTop,
      Brecovery * Real.exp (-(recoveryRate * (R / 4))) <
        min r (min 1 (P.reference.tube.radius / 2)) := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Brecovery * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Brecovery
    exact hLimit.eventually (Iio_mem_nhds
      (lt_min hr (lt_min zero_lt_one (half_pos P.reference.tube.radius_pos))))
  refine ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery,
    rate, hrate, hgap, L, hL, B, hB, ?_⟩
  filter_upwards [hRaw, hSmall] with R hRawR hSmallR
  intro hR z hz hSide
  let W := T.frames R hR
  let ξ := retainedCompactRecoveryCoordinates g Q R
    (negativeOrdinaryAmbientDifference coordinates w u incl R)
  let zero : Point → Fibre := fun _ ↦ 0
  let M := retainedCompactGramChange W.tube P.reference.tube 0 R zero ξ
  let N := retainedCompactGramChange P.reference.tube W.tube R 0 ξ zero
  let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
  let Dstate := retainedCompactPairFirstJet A₀ P.reference.tube R ξ z
  let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube R zero z
  obtain ⟨hBall, hPoint, hGerm, hSmooth, hJet, hRawForward, hRawReverse⟩ :=
    hRawR hR z hz hSide
  have hValue : ‖ξ z‖ ≤ r :=
    (((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_left _ _)
  have hDerivative : ‖fderiv ℝ ξ z‖ ≤ 1 :=
    ((((le_add_of_nonneg_left (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have hHalf : ‖ξ z‖ ≤ P.reference.tube.radius / 2 :=
    ((((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hM, hN, hMsize, hNsize, _, _⟩ :=
    hBounds (negativeBreakingPreglue coordinates w u R) W R ξ z hz
      hSmooth hValue hDerivative
  have hCentreNorm : ‖Dstate - Dcentre‖ ≤ Bc * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro j
    exact hCentre R ξ z hz hHalf j
  have hCentreScaled :
      ‖Dstate - Dcentre‖ ≤ Ccentre * Real.exp (-(recoveryRate * (R / 4))) := by
    calc
      _ ≤ Bc * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) := hCentreNorm
      _ ≤ Bc * (Brecovery * Real.exp (-(recoveryRate * (R / 4)))) :=
        mul_le_mul_of_nonneg_left hJet hBc.le
      _ = _ := by ring
  have hMnorm : ‖M z‖ ≤ L :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hMsize
  have hJN : ‖stripFibreJetField N z‖ ≤ L :=
    (norm_stripFibreJetField_le N z).trans hNsize
  have hErrors := retained_packetCentre_covariance_norm_le Dpre Dstate Dcentre
    (M z) (N z) (stripFibreJetField M z) (stripFibreJetField N z)
    hL.le (by positivity) hMnorm hJN hRawForward hRawReverse hCentreScaled
  refine ⟨hBall, hPoint, hGerm, hSmooth, hJet, hM, hN, hMsize, hNsize, ?_, ?_⟩
  · calc
      _ ≤ Braw * Real.exp (-(rate * (R / 2))) +
          L * L * (Ccentre * Real.exp (-(recoveryRate * (R / 4)))) := hErrors.1
      _ = Braw * Real.exp (-(rate * (R / 2))) +
          (L * L * Ccentre) * Real.exp (-(recoveryRate * (R / 4))) := by ring
      _ ≤ B * Real.exp (-(rate * (R / 2))) +
          B * Real.exp (-(recoveryRate * (R / 4))) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hRawB (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hForwardB (Real.exp_pos _).le)
      _ = _ := by ring
  · calc
      _ ≤ Braw * Real.exp (-(rate * (R / 2))) +
          Ccentre * Real.exp (-(recoveryRate * (R / 4))) := hErrors.2
      _ ≤ B * Real.exp (-(rate * (R / 2))) +
          B * Real.exp (-(recoveryRate * (R / 4))) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hRawB (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hReverseB (Real.exp_pos _).le)
      _ = _ := by ring

/-- The actual positive half-strip is compared with the same packet's
centre coefficient. Both errors and full Gram first jets have constants
chosen before R, with the two original decay scales left explicit. -/
theorem exists_positive_retainedCompact_packetCentre_halfStrip_error_exp
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    {right : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper middle.val right} {u : Strip A₀ outer middle}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry P.reference) (hPhysical : v.map = u.map)
    (hω : (sphereProductForm (Dart Edge)).IsNondegenerate)
    (hRate : EndpointRateSupplier A₀ L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper A₀ L₀ L₁) :
    ∃ Q : Features × Ambient → Fibre,
      ∃ recoveryRate > (0 : ℝ), δ < recoveryRate ∧
      ∃ Brecovery > (0 : ℝ), ∃ rate > (0 : ℝ), δ < rate ∧
      ∃ L > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
        let W := T.frames R hR
        let ξ := retainedCompactRecoveryCoordinates g Q (-R)
          (positiveOrdinaryAmbientDifference coordinates w u incl R)
        let zero : Point → Fibre := fun _ ↦ 0
        let M := retainedCompactGramChange W.tube P.reference.tube 0 (-R) zero ξ
        let N := retainedCompactGramChange P.reference.tube W.tube (-R) 0 ξ zero
        let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
        let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube (-R) zero z
        ξ z ∈ ball (0 : Fibre) P.reference.tube.radius ∧
          P.reference.tube.tube (z - (R, 0), ξ z) = stripMap (W.tube.map 0) z ∧
          ((fun q ↦ P.reference.tube.tube (q - (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brecovery * Real.exp (-(recoveryRate * (R / 4))) ∧
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          ‖M z‖ + ‖fderiv ℝ M z‖ ≤ L ∧
          ‖N z‖ + ‖fderiv ℝ N z‖ ≤ L ∧
          ‖Dpre - (M z).comp (Dcentre.comp (stripFibreJetField N z))‖ ≤
            B * (Real.exp (-(recoveryRate * (R / 4))) + Real.exp (-(rate * (R / 2)))) ∧
          ‖Dcentre - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤
            B * (Real.exp (-(recoveryRate * (R / 4))) + Real.exp (-(rate * (R / 2)))) := by
  obtain ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery,
      rate, hrate, hgap, Braw, hBraw, hRaw⟩ :=
    exists_positive_retainedCompact_halfStrip_rawError_exp T g hPhysical hω hRate hcol
  obtain ⟨r, hr, _, L, hL, hBounds⟩ :=
    exists_retainedCompact_readout_uniform_bounds P.reference T.coefficients
  obtain ⟨Bc, hBc, hCentre⟩ := exists_retainedCompact_packetCentre_bound P hData
  let Ccentre := Bc * Brecovery
  have hCcentre : 0 < Ccentre := mul_pos hBc hBrecovery
  let B := Braw + (L * L + 1) * Ccentre
  have hB : 0 < B := add_pos_of_pos_of_nonneg hBraw (by positivity)
  have hRawB : Braw ≤ B := le_add_of_nonneg_right (by positivity)
  have hForwardB : L * L * Ccentre ≤ B := by
    calc
      _ ≤ (L * L + 1) * Ccentre :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hCcentre.le
      _ ≤ B := le_add_of_nonneg_left hBraw.le
  have hReverseB : Ccentre ≤ B := by
    calc
      _ = 1 * Ccentre := (one_mul Ccentre).symm
      _ ≤ (L * L + 1) * Ccentre :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_self_nonneg L)) hCcentre.le
      _ ≤ B := le_add_of_nonneg_left hBraw.le
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hSmall : ∀ᶠ R : ℝ in atTop,
      Brecovery * Real.exp (-(recoveryRate * (R / 4))) <
        min r (min 1 (P.reference.tube.radius / 2)) := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Brecovery * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Brecovery
    exact hLimit.eventually (Iio_mem_nhds
      (lt_min hr (lt_min zero_lt_one (half_pos P.reference.tube.radius_pos))))
  refine ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery,
    rate, hrate, hgap, L, hL, B, hB, ?_⟩
  filter_upwards [hRaw, hSmall] with R hRawR hSmallR
  intro hR z hz hSide
  let W := T.frames R hR
  let ξ := retainedCompactRecoveryCoordinates g Q (-R)
    (positiveOrdinaryAmbientDifference coordinates w u incl R)
  let zero : Point → Fibre := fun _ ↦ 0
  let M := retainedCompactGramChange W.tube P.reference.tube 0 (-R) zero ξ
  let N := retainedCompactGramChange P.reference.tube W.tube (-R) 0 ξ zero
  let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
  let Dstate := retainedCompactPairFirstJet A₀ P.reference.tube (-R) ξ z
  let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube (-R) zero z
  obtain ⟨hBall, hPoint, hGerm, hSmooth, hJet, hRawForward, hRawReverse⟩ :=
    hRawR hR z hz hSide
  have hValue : ‖ξ z‖ ≤ r :=
    (((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_left _ _)
  have hDerivative : ‖fderiv ℝ ξ z‖ ≤ 1 :=
    ((((le_add_of_nonneg_left (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have hHalf : ‖ξ z‖ ≤ P.reference.tube.radius / 2 :=
    ((((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hM, hN, hMsize, hNsize, _, _⟩ :=
    hBounds (positiveBreakingPreglue coordinates w u R) W (-R) ξ z hz
      hSmooth hValue hDerivative
  have hCentreNorm : ‖Dstate - Dcentre‖ ≤ Bc * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro j
    exact hCentre (-R) ξ z hz hHalf j
  have hCentreScaled :
      ‖Dstate - Dcentre‖ ≤ Ccentre * Real.exp (-(recoveryRate * (R / 4))) := by
    calc
      _ ≤ Bc * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) := hCentreNorm
      _ ≤ Bc * (Brecovery * Real.exp (-(recoveryRate * (R / 4)))) :=
        mul_le_mul_of_nonneg_left hJet hBc.le
      _ = _ := by ring
  have hMnorm : ‖M z‖ ≤ L :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hMsize
  have hJN : ‖stripFibreJetField N z‖ ≤ L :=
    (norm_stripFibreJetField_le N z).trans hNsize
  have hErrors := retained_packetCentre_covariance_norm_le Dpre Dstate Dcentre
    (M z) (N z) (stripFibreJetField M z) (stripFibreJetField N z)
    hL.le (by positivity) hMnorm hJN hRawForward hRawReverse hCentreScaled
  refine ⟨hBall, hPoint, hGerm, hSmooth, hJet, hM, hN, hMsize, hNsize, ?_, ?_⟩
  · calc
      _ ≤ Braw * Real.exp (-(rate * (R / 2))) +
          L * L * (Ccentre * Real.exp (-(recoveryRate * (R / 4)))) := hErrors.1
      _ = Braw * Real.exp (-(rate * (R / 2))) +
          (L * L * Ccentre) * Real.exp (-(recoveryRate * (R / 4))) := by ring
      _ ≤ B * Real.exp (-(rate * (R / 2))) +
          B * Real.exp (-(recoveryRate * (R / 4))) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hRawB (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hForwardB (Real.exp_pos _).le)
      _ = _ := by ring
  · calc
      _ ≤ Braw * Real.exp (-(rate * (R / 2))) +
          Ccentre * Real.exp (-(recoveryRate * (R / 4))) := hErrors.2
      _ ≤ B * Real.exp (-(rate * (R / 2))) +
          B * Real.exp (-(recoveryRate * (R / 4))) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hRawB (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right hReverseB (Real.exp_pos _).le)
      _ = _ := by ring

end JainFirst.Pairwise.NativeRelativeContinuationSection
