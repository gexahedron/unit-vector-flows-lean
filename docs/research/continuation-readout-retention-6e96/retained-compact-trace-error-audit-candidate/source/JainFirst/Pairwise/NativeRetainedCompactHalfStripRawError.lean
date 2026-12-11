module

public import JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData

/-!
# Decay of both retained raw covariance errors on full endpoint half-strips

The original retained recovery provides one displacement field for each
actual preglue, with small value and full first derivative on the entire
quarter-neck half-strip. The original all-neck preglue certificate places
that region in an exact endpoint plateau after increasing only the neck
threshold. The physical residual estimate then gives exponential decay
of both raw covariance errors with its unchanged half-neck exponent.

The recovery Q, retained endpoint tube C, geometry g, preglue family T,
Hamiltonian, boundary data and weight are fixed before R. The negative
source shift is +R and the positive source shift is -R. The residual rate
is strictly greater than the original weight. The same Q's original
recovery ball, point identity, germ, smoothness and first-jet estimate are
returned jointly; its rate and constant also precede R. No residual is set
to zero.

Uncompiled source. The component-centre coefficient comparison, completed
cut maps, traces and the phase-sliced inverse remain separate attachments.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local instance retainedSignedErrorExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "Features" => (CobordismFixedBoundaryFeatures (D → R²) (D → Vec3))
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, D → UnitSphere)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} {C : FixedSphereProductReadout j₀ j₁ v δ Rcut}

variable {A : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {middle outer : HamiltonianChord A L₀ L₁}
  {coordinates : ChordFlowCoordinates A L₀ L₁ middle.val V}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}


/-- Both raw covariance errors decay on the entire negative endpoint
half-strip, using the original retained recovery, frame family and weight. -/
theorem exists_negative_retainedCompact_halfStrip_rawError_exp
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input middle.val} {u : Strip A middle outer}
    (T : NegativeCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hω : form.IsNondegenerate)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper A L₀ L₁) :
    ∃ Q : Features × Ambient → Fibre,
      ∃ recoveryRate > (0 : ℝ), δ < recoveryRate ∧
      ∃ Brecovery > (0 : ℝ), ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ openStrip, z.1 ≤ -(R / 4) →
        let W := T.frames R hR
        let ξ := retainedCompactRecoveryCoordinates g Q R
          (negativeOrdinaryAmbientDifference coordinates w u incl R)
        let zero : Point → Fibre := fun _ ↦ 0
        let M := retainedCompactGramChange W.tube C.tube 0 R zero ξ
        let N := retainedCompactGramChange C.tube W.tube R 0 ξ zero
        let Dpre := retainedCompactPairFirstJet A W.tube 0 zero z
        let Dcomp := retainedCompactPairFirstJet A C.tube R ξ z
        ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
          C.tube.tube (z + (R, 0), ξ z) = stripMap (W.tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brecovery * Real.exp (-(recoveryRate * (R / 4))) ∧
          ‖Dpre - (M z).comp (Dcomp.comp (stripFibreJetField N z))‖ ≤
            B * Real.exp (-(rate * (R / 2))) ∧
          ‖Dcomp - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤
            B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery, hRecovery⟩ :=
    exists_negative_retainedCompact_halfStripRecovery T g hPhysical hRate hcol
  obtain ⟨r, hr, _, Braw, hBraw, hBound⟩ :=
    exists_retainedCompact_rawJet_physical_error_bound C T.coefficients
  obtain ⟨rate, hrate, hgap, Bresidual, hBresidual, hResidual⟩ :=
    exists_negative_ambient_residual_global_exp incl T.preglue_at hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hSmall : ∀ᶠ R : ℝ in atTop,
      Brecovery * Real.exp (-(recoveryRate * (R / 4))) < min r 1 := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Brecovery * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Brecovery
    exact hLimit.eventually (Iio_mem_nhds (lt_min hr zero_lt_one))
  have hPlateau := (negative_retained_collar_data T.preglue_at).1
  refine ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery,
    rate, hrate, hgap, Braw * Bresidual, mul_pos hBraw hBresidual, ?_⟩
  filter_upwards [hRecovery, hResidual, hSmall, eventually_ge_atTop (2 * T.start)]
    with R hRecoveryR hResidualR hSmallR hPlateauR
  intro hR z hz hSide
  let W := T.frames R hR
  let ξ := retainedCompactRecoveryCoordinates g Q R
    (negativeOrdinaryAmbientDifference coordinates w u incl R)
  obtain ⟨hBall, hPoint, hGerm, hSmooth, hJet⟩ := hRecoveryR hR z hz hSide
  have hValue : ‖ξ z‖ ≤ r :=
    (((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_left _ _)
  have hDerivative : ‖fderiv ℝ ξ z‖ ≤ 1 :=
    (((le_add_of_nonneg_left (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_right _ _)
  have hzPlateau : z.1 ∈ Iic (-(T.start / 2) + 1) := by
    change z.1 ≤ -(T.start / 2) + 1
    linarith
  have hError := hBound (negativeBreakingPreglue coordinates w u R)
    W R ξ z hz hSmooth hValue hDerivative A hω hGerm
    (Iic (-(T.start / 2) + 1)) hPlateau hzPlateau
  have hScaled :
      Braw * ‖(show Ambient from mfderiv (sphereProductModel D) 𝓘(ℝ, Ambient) incl
        (stripMap (negativeBreakingPreglue coordinates w u R) z)
        (continuationNativeResidual K (negativeBreakingPreglue coordinates w u R) z))‖ ≤
          (Braw * Bresidual) * Real.exp (-(rate * (R / 2))) := by
    calc
      _ ≤ Braw * (Bresidual * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left (hResidualR z hz) hBraw.le
      _ = _ := by ring
  exact ⟨hBall, hPoint, hGerm, hSmooth, hJet,
    hError.1.trans hScaled, hError.2.trans hScaled⟩

/-- Both raw covariance errors decay on the entire positive endpoint
half-strip, using the original retained recovery, frame family and weight. -/
theorem exists_positive_retainedCompact_halfStrip_rawError_exp
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper middle.val output} {u : Strip A outer middle}
    (T : PositiveCompactFrames lowerBrane upperBrane δ coordinates w u)
    (g : FixedSphereProductReadoutGeometry C) (hPhysical : v.map = u.map)
    (hω : form.IsNondegenerate)
    (hRate : EndpointRateSupplier A L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper A L₀ L₁) :
    ∃ Q : Features × Ambient → Fibre,
      ∃ recoveryRate > (0 : ℝ), δ < recoveryRate ∧
      ∃ Brecovery > (0 : ℝ), ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ openStrip, R / 4 ≤ z.1 →
        let W := T.frames R hR
        let ξ := retainedCompactRecoveryCoordinates g Q (-R)
          (positiveOrdinaryAmbientDifference coordinates w u incl R)
        let zero : Point → Fibre := fun _ ↦ 0
        let M := retainedCompactGramChange W.tube C.tube 0 (-R) zero ξ
        let N := retainedCompactGramChange C.tube W.tube (-R) 0 ξ zero
        let Dpre := retainedCompactPairFirstJet A W.tube 0 zero z
        let Dcomp := retainedCompactPairFirstJet A C.tube (-R) ξ z
        ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
          C.tube.tube (z - (R, 0), ξ z) = stripMap (W.tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q - (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap (W.tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ Brecovery * Real.exp (-(recoveryRate * (R / 4))) ∧
          ‖Dpre - (M z).comp (Dcomp.comp (stripFibreJetField N z))‖ ≤
            B * Real.exp (-(rate * (R / 2))) ∧
          ‖Dcomp - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤
            B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery, hRecovery⟩ :=
    exists_positive_retainedCompact_halfStripRecovery T g hPhysical hRate hcol
  obtain ⟨r, hr, _, Braw, hBraw, hBound⟩ :=
    exists_retainedCompact_rawJet_physical_error_bound C T.coefficients
  obtain ⟨rate, hrate, hgap, Bresidual, hBresidual, hResidual⟩ :=
    exists_positive_ambient_residual_global_exp incl T.preglue_at hRate hcol
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hSmall : ∀ᶠ R : ℝ in atTop,
      Brecovery * Real.exp (-(recoveryRate * (R / 4))) < min r 1 := by
    have hLimit : Tendsto
        (fun R : ℝ ↦ Brecovery * Real.exp (-(recoveryRate * (R / 4))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hquarter.const_mul_atTop hRecoveryRate)).const_mul Brecovery
    exact hLimit.eventually (Iio_mem_nhds (lt_min hr zero_lt_one))
  have hPlateau := (positive_retained_collar_data T.preglue_at).1
  refine ⟨Q, recoveryRate, hRecoveryRate, hRecoveryGap, Brecovery, hBrecovery,
    rate, hrate, hgap, Braw * Bresidual, mul_pos hBraw hBresidual, ?_⟩
  filter_upwards [hRecovery, hResidual, hSmall, eventually_ge_atTop (2 * T.start)]
    with R hRecoveryR hResidualR hSmallR hPlateauR
  intro hR z hz hSide
  let W := T.frames R hR
  let ξ := retainedCompactRecoveryCoordinates g Q (-R)
    (positiveOrdinaryAmbientDifference coordinates w u incl R)
  obtain ⟨hBall, hPoint, hGerm, hSmooth, hJet⟩ := hRecoveryR hR z hz hSide
  have hValue : ‖ξ z‖ ≤ r :=
    (((le_add_of_nonneg_right (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_left _ _)
  have hDerivative : ‖fderiv ℝ ξ z‖ ≤ 1 :=
    (((le_add_of_nonneg_left (norm_nonneg _)).trans hJet).trans hSmallR.le).trans
      (min_le_right _ _)
  have hzPlateau : z.1 ∈ Ici (T.start / 2 - 1) := by
    change T.start / 2 - 1 ≤ z.1
    linarith
  have hGerm' : (fun q ↦ C.tube.tube (q + (-R, 0), ξ q)) =ᶠ[𝓝 z]
      stripMap (W.tube.map 0) := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hGerm
  have hError := hBound (positiveBreakingPreglue coordinates w u R)
    W (-R) ξ z hz hSmooth hValue hDerivative A hω hGerm'
    (Ici (T.start / 2 - 1)) hPlateau hzPlateau
  have hScaled :
      Braw * ‖(show Ambient from mfderiv (sphereProductModel D) 𝓘(ℝ, Ambient) incl
        (stripMap (positiveBreakingPreglue coordinates w u R) z)
        (continuationNativeResidual K (positiveBreakingPreglue coordinates w u R) z))‖ ≤
          (Braw * Bresidual) * Real.exp (-(rate * (R / 2))) := by
    calc
      _ ≤ Braw * (Bresidual * Real.exp (-(rate * (R / 2)))) :=
        mul_le_mul_of_nonneg_left (hResidualR z hz) hBraw.le
      _ = _ := by ring
  exact ⟨hBall, hPoint, hGerm, hSmooth, hJet,
    hError.1.trans hScaled, hError.2.trans hScaled⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
