module

public import JainFirst.Pairwise.NativeRetainedCompactPacketCentrePointwiseError
public import JainFirst.Pairwise.NativeRetainedCompactRecoveryReadback
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Complete half-strip coefficient estimates for a supplied original recovery

The caller supplies one native recovery with the construction certificates
retained by the original strong supplier. No Q is selected here. The regional
first-jet estimate is derived from those certificates, then the actual
ambient and native-residual decay bounds give uniform comparison with the
centre coefficient of the same original packet P.

The same Q may therefore retain its closed-boundary smoothness and trace
certificates while receiving these coefficient estimates. The original tube,
radius, weight, full Hamiltonian, endpoint supports and frame family stay fixed.

Uncompiled source. These are pointwise full-jet coefficient estimates, before
the completed cutoff maps and density/weight factors are assembled.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Native.Slice.Block (stripFibreJetField stripClosed_mem_nhds)
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance retainedStrongHalfStripComparisonExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Fibre" => Dart Edge → R²
local notation "Features" => CobordismFixedBoundaryFeatures (Dart Edge → R²) (Dart Edge → Vec3)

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
local notation "ι" => sphereProductInclusion (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

variable {A₀ : StripData (sphereProductForm (Dart Edge))}
  {K : ContinuationData (sphereProductForm (Dart Edge))}
  {lower upper : ChordInterval → Set (Dart Edge → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
  {preInput preOutput : C(ChordInterval, Dart Edge → UnitSphere)}

variable {L₀ L₁ : Set (Dart Edge → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {middle outer : HamiltonianChord A₀ L₀ L₁}
  {coordinates : ChordFlowCoordinates A₀ L₀ L₁ middle.val V}

private theorem retainedComparison_ambientDifference_contDiffAt
    (m n : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel (Dart Edge)) ∞
      (stripMap m) Floer.closedStrip)
    (hn : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel (Dart Edge)) ∞
      (stripMap n) Floer.closedStrip)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) :
    ContDiffAt ℝ ∞
      (fun q : Point ↦ incl (stripMap m q) - incl (stripMap n (q + (shift, 0)))) z := by
  have hmA : ContDiffOn ℝ ∞ (incl ∘ stripMap m) Floer.closedStrip :=
    ((cobordismFixedBoundary_sphereProductInclusion (Dart Edge)).contMDiff.comp_contMDiffOn hm).contDiffOn
  have hnA : ContDiffOn ℝ ∞ (incl ∘ stripMap n) Floer.closedStrip :=
    ((cobordismFixedBoundary_sphereProductInclusion (Dart Edge)).contMDiff.comp_contMDiffOn hn).contDiffOn
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) :
      q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  exact (hmA.sub (hnA.comp (contDiff_id.add contDiff_const).contDiffOn hShift)).contDiffAt
    (stripClosed_mem_nhds hz)

private theorem retainedComparison_scaled_error_bounds
    (L Braw Bcentre Brecovery Bresidual E residual jet forward reverse : ℝ)
    (hBraw : 0 ≤ Braw) (hBcentre : 0 ≤ Bcentre)
    (hBrecovery : 0 ≤ Brecovery) (hE : 0 ≤ E)
    (hResidual : residual ≤ Bresidual * E) (hJet : jet ≤ Brecovery * E)
    (hForward : forward ≤ Braw * residual + L * L * (Bcentre * jet))
    (hReverse : reverse ≤ Braw * residual + Bcentre * jet) :
    forward ≤ (Braw * Bresidual + (L * L + 1) * (Bcentre * Brecovery)) * E ∧
      reverse ≤ (Braw * Bresidual + (L * L + 1) * (Bcentre * Brecovery)) * E := by
  have hProduct : 0 ≤ Bcentre * Brecovery := mul_nonneg hBcentre hBrecovery
  have hAdded : 0 ≤ (L * L) * (Bcentre * Brecovery) :=
    mul_nonneg (mul_self_nonneg L) hProduct
  have hF := add_le_add
    (mul_le_mul_of_nonneg_left hResidual hBraw)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJet hBcentre)
      (mul_self_nonneg L))
  have hR := add_le_add
    (mul_le_mul_of_nonneg_left hResidual hBraw)
    (mul_le_mul_of_nonneg_left hJet hBcentre)
  constructor
  · calc
      forward ≤ Braw * (Bresidual * E) + L * L * (Bcentre * (Brecovery * E)) :=
        hForward.trans hF
      _ = (Braw * Bresidual + L * L * (Bcentre * Brecovery)) * E := by ring
      _ ≤ (Braw * Bresidual + (L * L + 1) * (Bcentre * Brecovery)) * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        nlinarith only [hProduct]
  · calc
      reverse ≤ Braw * (Bresidual * E) + Bcentre * (Brecovery * E) :=
        hReverse.trans hR
      _ = (Braw * Bresidual + Bcentre * Brecovery) * E := by ring
      _ ≤ (Braw * Bresidual + (L * L + 1) * (Bcentre * Brecovery)) * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        nlinarith only [hAdded]

/-- For the supplied original native recovery, both complete negative
half-strip covariance comparisons approach the centre of the same P.
All constants precede R; the caller retains this Q's separate trace certificates. -/
theorem exists_negative_retainedCompact_halfStrip_comparison_of_nativeRecovery
    {w : ContinuationStrip K lower upper preInput middle.val} {u : Strip A₀ middle outer}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    (U : Set Features) (Q : Features × Ambient → Fibre) (ρ : ℝ)
    (hU : IsOpen U)
    (hKU : range (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix) ⊆ U)
    (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hZero : ∀ q : Square,
      Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q, 0) = 0)
    (hRecover : ∀ (q : Square) (y : Target),
      incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ →
        let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
          incl y - incl (v.map q))
        x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius P.reference.tube.radius) ∧
          g.physicalCompactTube.tube (q, x) = y)
    (hPhysical : v.map = u.map)
    (hω : (sphereProductForm (Dart Edge)).IsNondegenerate)
    (hRate : EndpointRateSupplier A₀ L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper A₀ L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧
      ∃ Brecovery > (0 : ℝ), ∃ L > (0 : ℝ), ∃ Berror > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
        let W := T.frames R hR
        let ξ := retainedCompactRecoveryCoordinates g Q R (negativeOrdinaryAmbientDifference coordinates w u incl R)
        (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
          ξ z ∈ ball (0 : Fibre) P.reference.tube.radius ∧
            P.reference.tube.tube (z + (R, 0), ξ z) = stripMap (W.tube.map 0) z) ∧
        (∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
          let zero : Point → Fibre := fun _ ↦ 0
          let M := retainedCompactGramChange W.tube P.reference.tube 0 R zero ξ
          let N := retainedCompactGramChange P.reference.tube W.tube R 0 ξ zero
          let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
          let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube R zero z
          ((fun q ↦ P.reference.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brecovery * Real.exp (-(rate * (R / 4))) ∧
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          ‖M z‖ + ‖fderiv ℝ M z‖ ≤ L ∧
          ‖N z‖ + ‖fderiv ℝ N z‖ ≤ L ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (W.tube.ambientShift ι 0) z x)) 0‖ ≤ L ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (P.reference.tube.ambientShift ι R) z x)) (ξ z)‖ ≤ L ∧
          ‖Dpre - (M z).comp (Dcentre.comp (stripFibreJetField N z))‖ ≤
            Berror * Real.exp (-(rate * (R / 4))) ∧
          ‖Dcentre - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤
            Berror * Real.exp (-(rate * (R / 4)))) := by
  obtain ⟨Bregional, hBregional, hRegional⟩ :=
    exists_retainedCompact_regionalRecovery_bound_of_native
      g U Q ρ hU hKU hρ hQ hZero hRecover
  obtain ⟨r, hr, _, L, hL, Braw, hBraw, Bcentre, hBcentre, hCompare⟩ :=
    exists_retainedCompact_packetCentre_pointwise_error_bound P hData T.coefficients
  obtain ⟨recoveryRate, hRecoveryRate, hRecoveryGap, Bambient, hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  obtain ⟨residualRate, hResidualRate, hResidualGap, Bresidual, hBresidual, hResidual⟩ :=
    exists_negative_ambient_residual_global_exp incl T.preglue_at hRate hcol
  let rate := min recoveryRate residualRate
  have hrate : 0 < rate := lt_min hRecoveryRate hResidualRate
  have hgap : δ < rate := lt_min hRecoveryGap hResidualGap
  let Brecovery := Bregional * Bambient
  have hBrecovery : 0 < Brecovery := mul_pos hBregional hBambient
  let Berror := Braw * Bresidual + (L * L + 1) * (Bcentre * Brecovery)
  have hBerror : 0 < Berror := by
    dsimp only [Berror]
    positivity
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hAmbientSmall : ∀ᶠ R : ℝ in atTop,
      Bambient * Real.exp (-(recoveryRate * (R / 4))) < ρ / 2 := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Bambient * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Bambient
    exact hLimit.eventually (Iio_mem_nhds (half_pos hρ))
  have hRecoverySmall : ∀ᶠ R : ℝ in atTop,
      Brecovery * Real.exp (-(recoveryRate * (R / 4))) < min r 1 := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Brecovery * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Brecovery
    exact hLimit.eventually (Iio_mem_nhds (lt_min hr zero_lt_one))
  have hPlateau := (negative_retained_collar_data T.preglue_at).1
  refine ⟨rate, hrate, hgap, Brecovery, hBrecovery, L, hL, Berror, hBerror, ?_⟩
  filter_upwards [hAmbient, hResidual, hAmbientSmall, hRecoverySmall,
    eventually_ge_atTop (2 * T.start), eventually_ge_atTop (0 : ℝ)]
    with R hAmbientR hResidualR hAmbientSmallR hRecoverySmallR hPlateauR hRzero
  intro hR
  let W := T.frames R hR
  let e := negativeOrdinaryAmbientDifference coordinates w u incl R
  let ξ := retainedCompactRecoveryCoordinates g Q R e
  have hDifference (q : Point) : e q =
      incl (stripMap (W.tube.map 0) q) -
        incl (stripMap v.map (q + (R, 0))) := by
    rw [(T.frames R hR).centre_map, hPhysical]
    rfl
  refine ⟨?_, ?_⟩
  · intro z hz hSide
    have heSmall : ‖e z‖ < ρ :=
      (hAmbientR.1 z hz hSide).trans_lt
        (hAmbientSmallR.trans_le (half_le_self hρ.le))
    exact retainedCompactRecoveryCoordinates_nativeReadback
      g Q ρ hRecover R e z _ (hDifference z) heSmall
  · intro z hz hSide
    have he : ContDiffAt ℝ ∞ e z :=
      retainedComparison_ambientDifference_contDiffAt
        (negativeBreakingPreglue coordinates w u R) u.map
        (T.preglue_at.at_length R hR).smooth u.smooth R hz
    have hSize := hAmbientR.2 z hz hSide
    have heSmall : ‖e z‖ ≤ ρ / 2 :=
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hAmbientSmallR.le
    obtain ⟨hSmooth, hJet, _⟩ := hRegional R e z hz he heSmall
    have hRecoveryJet : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
        Brecovery * Real.exp (-(recoveryRate * (R / 4))) := by
      exact hJet.trans
        ((mul_le_mul_of_nonneg_left hSize hBregional.le).trans_eq (by dsimp [Brecovery]; ring))
    have hValue : ‖ξ z‖ ≤ r :=
      (((le_add_of_nonneg_right (norm_nonneg _)).trans hRecoveryJet).trans
        hRecoverySmallR.le).trans (min_le_left _ _)
    have hDerivative : ‖fderiv ℝ ξ z‖ ≤ 1 :=
      (((le_add_of_nonneg_left (norm_nonneg _)).trans hRecoveryJet).trans
        hRecoverySmallR.le).trans (min_le_right _ _)
    have hGerm : (fun q ↦ P.reference.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
        stripMap (W.tube.map 0) :=
      retainedCompactRecoveryCoordinates_nativeReadback_germ
        g Q ρ hRecover R e (stripMap (W.tube.map 0)) z hDifference
        he.continuousAt (heSmall.trans_lt (half_lt_self hρ))
    have hzPlateau : z.1 ∈ Iic (-(T.start / 2) + 1) := by
      change z.1 ≤ -(T.start / 2) + 1
      linarith
    obtain ⟨hM, hN, hMsize, hNsize, hReaderPre, hReaderComp, _, hForward, hReverse⟩ :=
      hCompare (negativeBreakingPreglue coordinates w u R) W R ξ z
        hz hSmooth hValue hDerivative hω hGerm
        (Iic (-(T.start / 2) + 1)) hPlateau hzPlateau
    have hQuarterNonneg : (0 : ℝ) ≤ R / 4 := div_nonneg hRzero (by norm_num)
    have hExpRecovery :
        Real.exp (-(recoveryRate * (R / 4))) ≤ Real.exp (-(rate * (R / 4))) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hQuarterNonneg)
    have hExpResidual :
        Real.exp (-(residualRate * (R / 2))) ≤ Real.exp (-(rate * (R / 4))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      calc
        rate * (R / 4) ≤ residualRate * (R / 4) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hQuarterNonneg
        _ ≤ residualRate * (R / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hResidualRate.le
    have hRecoveryCommon : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
        Brecovery * Real.exp (-(rate * (R / 4))) :=
      hRecoveryJet.trans (mul_le_mul_of_nonneg_left hExpRecovery hBrecovery.le)
    let residual : Ambient :=
      mfderiv (sphereProductModel (Dart Edge)) 𝓘(ℝ, Ambient) incl
        (stripMap (negativeBreakingPreglue coordinates w u R) z)
        (continuationNativeResidual K (negativeBreakingPreglue coordinates w u R) z)
    have hResidualCommon : ‖residual‖ ≤ Bresidual * Real.exp (-(rate * (R / 4))) :=
      (hResidualR z hz).trans (mul_le_mul_of_nonneg_left hExpResidual hBresidual.le)
    have hErrors := retainedComparison_scaled_error_bounds
      L Braw Bcentre Brecovery Bresidual (Real.exp (-(rate * (R / 4))))
      ‖residual‖ (‖ξ z‖ + ‖fderiv ℝ ξ z‖) _ _
      hBraw.le hBcentre.le hBrecovery.le (Real.exp_pos _).le
      hResidualCommon hRecoveryCommon hForward hReverse
    exact ⟨hGerm, hSmooth, hRecoveryCommon, hM, hN, hMsize, hNsize,
      hReaderPre, hReaderComp, hErrors.1, hErrors.2⟩

/-- For the supplied original native recovery, both complete positive
half-strip covariance comparisons approach the centre of the same P.
All constants precede R; the caller retains this Q's separate trace certificates. -/
theorem exists_positive_retainedCompact_halfStrip_comparison_of_nativeRecovery
    {w : ContinuationStrip K lower upper middle.val preOutput} {u : Strip A₀ outer middle}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (g : FixedSphereProductReadoutGeometry P.reference)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    (U : Set Features) (Q : Features × Ambient → Fibre) (ρ : ℝ)
    (hU : IsOpen U)
    (hKU : range (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix) ⊆ U)
    (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hZero : ∀ q : Square,
      Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q, 0) = 0)
    (hRecover : ∀ (q : Square) (y : Target),
      incl y - incl (v.map q) ∈ ball (0 : Ambient) ρ →
        let x := Q (cobordismFixedBoundaryFeature incl v.map g.ambientFrame.matrix q,
          incl y - incl (v.map q))
        x ∈ ball (0 : Fibre) (min g.physicalCompactTube.radius P.reference.tube.radius) ∧
          g.physicalCompactTube.tube (q, x) = y)
    (hPhysical : v.map = u.map)
    (hω : (sphereProductForm (Dart Edge)).IsNondegenerate)
    (hRate : EndpointRateSupplier A₀ L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper A₀ L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧
      ∃ Brecovery > (0 : ℝ), ∃ L > (0 : ℝ), ∃ Berror > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
        let W := T.frames R hR
        let ξ := retainedCompactRecoveryCoordinates g Q (-R) (positiveOrdinaryAmbientDifference coordinates w u incl R)
        (∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
          ξ z ∈ ball (0 : Fibre) P.reference.tube.radius ∧
            P.reference.tube.tube (z + (-R, 0), ξ z) = stripMap (W.tube.map 0) z) ∧
        (∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
          let zero : Point → Fibre := fun _ ↦ 0
          let M := retainedCompactGramChange W.tube P.reference.tube 0 (-R) zero ξ
          let N := retainedCompactGramChange P.reference.tube W.tube (-R) 0 ξ zero
          let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
          let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube (-R) zero z
          ((fun q ↦ P.reference.tube.tube (q + (-R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brecovery * Real.exp (-(rate * (R / 4))) ∧
          ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          ‖M z‖ + ‖fderiv ℝ M z‖ ≤ L ∧
          ‖N z‖ + ‖fderiv ℝ N z‖ ≤ L ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (W.tube.ambientShift ι 0) z x)) 0‖ ≤ L ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (P.reference.tube.ambientShift ι (-R)) z x)) (ξ z)‖ ≤ L ∧
          ‖Dpre - (M z).comp (Dcentre.comp (stripFibreJetField N z))‖ ≤
            Berror * Real.exp (-(rate * (R / 4))) ∧
          ‖Dcentre - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤
            Berror * Real.exp (-(rate * (R / 4)))) := by
  obtain ⟨Bregional, hBregional, hRegional⟩ :=
    exists_retainedCompact_regionalRecovery_bound_of_native
      g U Q ρ hU hKU hρ hQ hZero hRecover
  obtain ⟨r, hr, _, L, hL, Braw, hBraw, Bcentre, hBcentre, hCompare⟩ :=
    exists_retainedCompact_packetCentre_pointwise_error_bound P hData T.coefficients
  obtain ⟨recoveryRate, hRecoveryRate, hRecoveryGap, Bambient, hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  obtain ⟨residualRate, hResidualRate, hResidualGap, Bresidual, hBresidual, hResidual⟩ :=
    exists_positive_ambient_residual_global_exp incl T.preglue_at hRate hcol
  let rate := min recoveryRate residualRate
  have hrate : 0 < rate := lt_min hRecoveryRate hResidualRate
  have hgap : δ < rate := lt_min hRecoveryGap hResidualGap
  let Brecovery := Bregional * Bambient
  have hBrecovery : 0 < Brecovery := mul_pos hBregional hBambient
  let Berror := Braw * Bresidual + (L * L + 1) * (Bcentre * Brecovery)
  have hBerror : 0 < Berror := by
    dsimp only [Berror]
    positivity
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hAmbientSmall : ∀ᶠ R : ℝ in atTop,
      Bambient * Real.exp (-(recoveryRate * (R / 4))) < ρ / 2 := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Bambient * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Bambient
    exact hLimit.eventually (Iio_mem_nhds (half_pos hρ))
  have hRecoverySmall : ∀ᶠ R : ℝ in atTop,
      Brecovery * Real.exp (-(recoveryRate * (R / 4))) < min r 1 := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Brecovery * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Brecovery
    exact hLimit.eventually (Iio_mem_nhds (lt_min hr zero_lt_one))
  have hPlateau := (positive_retained_collar_data T.preglue_at).1
  refine ⟨rate, hrate, hgap, Brecovery, hBrecovery, L, hL, Berror, hBerror, ?_⟩
  filter_upwards [hAmbient, hResidual, hAmbientSmall, hRecoverySmall,
    eventually_ge_atTop (2 * T.start), eventually_ge_atTop (0 : ℝ)]
    with R hAmbientR hResidualR hAmbientSmallR hRecoverySmallR hPlateauR hRzero
  intro hR
  let W := T.frames R hR
  let e := positiveOrdinaryAmbientDifference coordinates w u incl R
  let ξ := retainedCompactRecoveryCoordinates g Q (-R) e
  have hDifference (q : Point) : e q =
      incl (stripMap (W.tube.map 0) q) -
        incl (stripMap v.map (q + (-R, 0))) := by
    rw [(T.frames R hR).centre_map, hPhysical]
    simp only [e, positiveOrdinaryAmbientDifference, sub_eq_add_neg, Prod.neg_mk, neg_zero]
  refine ⟨?_, ?_⟩
  · intro z hz hSide
    have heSmall : ‖e z‖ < ρ :=
      (hAmbientR.1 z hz hSide).trans_lt
        (hAmbientSmallR.trans_le (half_le_self hρ.le))
    exact retainedCompactRecoveryCoordinates_nativeReadback
      g Q ρ hRecover (-R) e z _ (hDifference z) heSmall
  · intro z hz hSide
    have he : ContDiffAt ℝ ∞ e z := by
      change ContDiffAt ℝ ∞ (fun q : Point ↦
        incl (stripMap (positiveBreakingPreglue coordinates w u R) q) -
          incl (stripMap u.map (q - (R, 0)))) z
      simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
        retainedComparison_ambientDifference_contDiffAt
          (positiveBreakingPreglue coordinates w u R) u.map
          (T.preglue_at.at_length R hR).smooth u.smooth (-R) hz
    have hSize := hAmbientR.2 z hz hSide
    have heSmall : ‖e z‖ ≤ ρ / 2 :=
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hAmbientSmallR.le
    obtain ⟨hSmooth, hJet, _⟩ := hRegional (-R) e z hz he heSmall
    have hRecoveryJet : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
        Brecovery * Real.exp (-(recoveryRate * (R / 4))) := by
      exact hJet.trans
        ((mul_le_mul_of_nonneg_left hSize hBregional.le).trans_eq (by dsimp [Brecovery]; ring))
    have hValue : ‖ξ z‖ ≤ r :=
      (((le_add_of_nonneg_right (norm_nonneg _)).trans hRecoveryJet).trans
        hRecoverySmallR.le).trans (min_le_left _ _)
    have hDerivative : ‖fderiv ℝ ξ z‖ ≤ 1 :=
      (((le_add_of_nonneg_left (norm_nonneg _)).trans hRecoveryJet).trans
        hRecoverySmallR.le).trans (min_le_right _ _)
    have hGerm : (fun q ↦ P.reference.tube.tube (q + (-R, 0), ξ q)) =ᶠ[𝓝 z]
        stripMap (W.tube.map 0) :=
      retainedCompactRecoveryCoordinates_nativeReadback_germ
        g Q ρ hRecover (-R) e (stripMap (W.tube.map 0)) z hDifference
        he.continuousAt (heSmall.trans_lt (half_lt_self hρ))
    have hzPlateau : z.1 ∈ Ici (T.start / 2 - 1) := by
      change T.start / 2 - 1 ≤ z.1
      linarith
    obtain ⟨hM, hN, hMsize, hNsize, hReaderPre, hReaderComp, _, hForward, hReverse⟩ :=
      hCompare (positiveBreakingPreglue coordinates w u R) W (-R) ξ z
        hz hSmooth hValue hDerivative hω hGerm
        (Ici (T.start / 2 - 1)) hPlateau hzPlateau
    have hQuarterNonneg : (0 : ℝ) ≤ R / 4 := div_nonneg hRzero (by norm_num)
    have hExpRecovery :
        Real.exp (-(recoveryRate * (R / 4))) ≤ Real.exp (-(rate * (R / 4))) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hQuarterNonneg)
    have hExpResidual :
        Real.exp (-(residualRate * (R / 2))) ≤ Real.exp (-(rate * (R / 4))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      calc
        rate * (R / 4) ≤ residualRate * (R / 4) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hQuarterNonneg
        _ ≤ residualRate * (R / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hResidualRate.le
    have hRecoveryCommon : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤
        Brecovery * Real.exp (-(rate * (R / 4))) :=
      hRecoveryJet.trans (mul_le_mul_of_nonneg_left hExpRecovery hBrecovery.le)
    let residual : Ambient :=
      mfderiv (sphereProductModel (Dart Edge)) 𝓘(ℝ, Ambient) incl
        (stripMap (positiveBreakingPreglue coordinates w u R) z)
        (continuationNativeResidual K (positiveBreakingPreglue coordinates w u R) z)
    have hResidualCommon : ‖residual‖ ≤ Bresidual * Real.exp (-(rate * (R / 4))) :=
      (hResidualR z hz).trans (mul_le_mul_of_nonneg_left hExpResidual hBresidual.le)
    have hErrors := retainedComparison_scaled_error_bounds
      L Braw Bcentre Brecovery Bresidual (Real.exp (-(rate * (R / 4))))
      ‖residual‖ (‖ξ z‖ + ‖fderiv ℝ ξ z‖) _ _
      hBraw.le hBcentre.le hBrecovery.le (Real.exp_pos _).le
      hResidualCommon hRecoveryCommon hForward hReverse
    exact ⟨hGerm, hSmooth, hRecoveryCommon, hM, hN, hMsize, hNsize,
      hReaderPre, hReaderComp, hErrors.1, hErrors.2⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
