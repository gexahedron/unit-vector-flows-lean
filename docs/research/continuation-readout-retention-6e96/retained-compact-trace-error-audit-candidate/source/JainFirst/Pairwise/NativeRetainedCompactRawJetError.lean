module

public import JainFirst.Pairwise.NativeRetainedCompactReadoutUniform
public import JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Uniform raw-jet covariance error for the original compact readout

The two already derived covariance identities contain two reader terms.
The uniform reader and Gram bounds control their operator norm by one
constant times the same actual ambient Hamiltonian residual. Equality
of those ambient residuals follows from the recovered physical germ and
the full chain rule. Neither residual is assumed to vanish.

The constant precedes every framed preglue, source shift, recovered
displacement and endpoint datum. This is a finite raw-jet estimate.
The original endpoints, chart, radius, weight and phase are not reselected.
Completed cut maps, residual decay and the final phase-sliced inverse
remain separate attachments.

Uncompiled research source; no compiler or mathematical acceptance of
the whole sliced-inverse action is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local instance retainedRawErrorExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

/-- The actual ambient residual is determined by the physical map germ,
without a zero equation or a choice of coordinates. -/
private theorem retained_ambientResidual_eq_of_germ
    {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (J : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W)
    {τ₀ τ₁ : Point × E → W} {ξ₀ ξ₁ : Point → E} {z : Point}
    (hτ₀ : DifferentiableAt ℝ τ₀ (z, ξ₀ z))
    (hτ₁ : DifferentiableAt ℝ τ₁ (z, ξ₁ z))
    (hξ₀ : DifferentiableAt ℝ ξ₀ z) (hξ₁ : DifferentiableAt ℝ ξ₁ z)
    (hGerm : (fun q ↦ τ₀ (q, ξ₀ q)) =ᶠ[𝓝 z] fun q ↦ τ₁ (q, ξ₁ q)) :
    tubeAmbientResidualH J X τ₀ z (pointJet ξ₀ z) =
      tubeAmbientResidualH J X τ₁ z (pointJet ξ₁ z) := by
  have h₀ (a : Point) := fderiv_tube_section_apply hτ₀ hξ₀ a
  have h₁ (a : Point) := fderiv_tube_section_apply hτ₁ hξ₁ a
  have e₀ : tubeAmbientResidualH J X τ₀ z (pointJet ξ₀ z) =
      fderiv ℝ (fun q ↦ τ₀ (q, ξ₀ q)) z (1, 0) +
        J (z.2, τ₀ (z, ξ₀ z))
          (fderiv ℝ (fun q ↦ τ₀ (q, ξ₀ q)) z (0, 1) - X (z.2, τ₀ (z, ξ₀ z))) := by
    rw [h₀, h₀]
    simp only [tubeAmbientResidualH, pointJet]
  have e₁ : tubeAmbientResidualH J X τ₁ z (pointJet ξ₁ z) =
      fderiv ℝ (fun q ↦ τ₁ (q, ξ₁ q)) z (1, 0) +
        J (z.2, τ₁ (z, ξ₁ z))
          (fderiv ℝ (fun q ↦ τ₁ (q, ξ₁ q)) z (0, 1) - X (z.2, τ₁ (z, ξ₁ z))) := by
    rw [h₁, h₁]
    simp only [tubeAmbientResidualH, pointJet]
  rw [e₀, e₁, hGerm.fderiv_eq, hGerm.self_of_nhds]

/-- Taking the fibre-reader derivative on the actual residual costs its
operator norm, with the original norms on all spaces. -/
private theorem retained_readerResidual_norm_le
    {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (J : ℝ × W → W →L[ℝ] W) (X : ℝ × W → W)
    (τ : Point × E → W) (z : Point) (j : E × E × E) {B : ℝ} (hB : 0 ≤ B)
    (hReader : ‖fderiv ℝ (fun x : E ↦
      cobordismFixedBoundary_smoothLeftInverse (vertical τ z x)) j.1‖ ≤ B) :
    ‖tubeReaderResidualCoefficient J X τ z j‖ ≤
      B * ‖tubeAmbientResidualH J X τ z j‖ := by
  let R := fderiv ℝ (fun x : E ↦
    cobordismFixedBoundary_smoothLeftInverse (vertical τ z x)) j.1
  let e := tubeAmbientResidualH J X τ z j
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg e))
  intro a
  change ‖R a e‖ ≤ (B * ‖e‖) * ‖a‖
  calc
    _ ≤ ‖R a‖ * ‖e‖ := (R a).le_opNorm e
    _ ≤ (B * ‖a‖) * ‖e‖ := mul_le_mul_of_nonneg_right
      ((R.le_opNorm a).trans (mul_le_mul_of_nonneg_right hReader (norm_nonneg a)))
        (norm_nonneg e)
    _ = _ := by ring

/-- The two reader terms give an operator estimate on all raw jet slots.
The covariance identity is supplied by the native theorem in the caller. -/
private theorem retained_raw_covariance_norm_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₀ D₁ : (E × E × E) →L[ℝ] E)
    (M N E₀ E₁ : E →L[ℝ] E)
    (JN : (E × E × E) →L[ℝ] (E × E × E))
    {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hM : ‖M‖ ≤ B) (hN : ‖N‖ ≤ B)
    (hE₀ : ‖E₀‖ ≤ B * ρ) (hE₁ : ‖E₁‖ ≤ B * ρ)
    (hCov : ∀ j, D₀ j = M (D₁ (JN j)) + E₀ j.1 - M (E₁ (N j.1))) :
    ‖D₀ - M.comp (D₁.comp JN)‖ ≤ (B + B * B * B) * ρ := by
  have hBρ : 0 ≤ B * ρ := mul_nonneg hB hρ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro j
  have hFirst : ‖j.1‖ ≤ ‖j‖ := by
    change ‖j.1‖ ≤ max ‖j.1‖ ‖j.2‖
    exact le_max_left _ _
  have hNFirst : ‖N j.1‖ ≤ B * ‖j‖ :=
    (N.le_opNorm _).trans (mul_le_mul hN hFirst (norm_nonneg _) hB)
  have hE0First : ‖E₀ j.1‖ ≤ (B * ρ) * ‖j‖ :=
    (E₀.le_opNorm _).trans (mul_le_mul hE₀ hFirst (norm_nonneg _) hBρ)
  have hE1First : ‖E₁ (N j.1)‖ ≤ (B * ρ) * (B * ‖j‖) :=
    (E₁.le_opNorm _).trans (mul_le_mul hE₁ hNFirst (norm_nonneg _) hBρ)
  have hTransport : ‖M (E₁ (N j.1))‖ ≤ B * ((B * ρ) * (B * ‖j‖)) :=
    (M.le_opNorm _).trans (mul_le_mul hM hE1First (norm_nonneg _) hB)
  have hError : (D₀ - M.comp (D₁.comp JN)) j = E₀ j.1 - M (E₁ (N j.1)) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    rw [hCov]
    abel
  rw [hError]
  calc
    _ ≤ ‖E₀ j.1‖ + ‖M (E₁ (N j.1))‖ := norm_sub_le _ _
    _ ≤ (B * ρ) * ‖j‖ + B * ((B * ρ) * (B * ‖j‖)) :=
      add_le_add hE0First hTransport
    _ = ((B + B * B * B) * ρ) * ‖j‖ := by ring

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "I" => sphereProductModel D
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance retainedRawErrorFeatureJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
  {form : SmoothTwoForm I Target} {K₀ : ContinuationData form}
  {input₀ output₀ : C(ChordInterval, Target)}
  {v : ContinuationStrip K₀ (fun _ ↦ range j₀) (fun _ ↦ range j₁) input₀ output₀}
  {δ Rcut : ℝ} (C : FixedSphereProductReadout j₀ j₁ v δ Rcut)
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set Target}
  {lowerBrane upperBrane : ChordInterval → BraneData I Target}
  {input output : C(ChordInterval, Target)}

/-- Both full raw-jet errors are controlled by the actual ambient
Hamiltonian residual of the same preglue map. The one constant is fixed
before the preglue, shift, recovered state and endpoint datum. -/
theorem exists_retainedCompact_rawJet_covariance_error_bound
    (A : FixedCoefficients incl F) :
    ∃ r > (0 : ℝ), r < C.tube.radius ∧ ∃ B > (0 : ℝ),
      ∀ (centre : C(Square, Target))
        (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
        (shift : ℝ) (ξ : Point → Fibre) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ ξ z →
        ‖ξ z‖ ≤ r → ‖fderiv ℝ ξ z‖ ≤ 1 →
        ∀ (P : StripData form), form.IsNondegenerate →
        (fun q ↦ C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z] stripMap (W.tube.map 0) →
        let zero : Point → Fibre := fun _ ↦ 0
        let M := retainedCompactGramChange W.tube C.tube 0 shift zero ξ
        let N := retainedCompactGramChange C.tube W.tube shift 0 ξ zero
        let Dpre := retainedCompactPairFirstJet P W.tube 0 zero z
        let Dcomp := retainedCompactPairFirstJet P C.tube shift ξ z
        let residual := tubeAmbientResidualH (retainedCompactAmbientStructure C P)
          (retainedCompactAmbientHamiltonian C P) (W.tube.ambientShift ι 0) z (pointJet zero z)
        ‖Dpre - (M z).comp (Dcomp.comp (stripFibreJetField N z))‖ ≤ B * ‖residual‖ ∧
          ‖Dcomp - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤ B * ‖residual‖ := by
  obtain ⟨r, hr, hrC, L, hL, hBounds⟩ := exists_retainedCompact_readout_uniform_bounds C A
  refine ⟨r, hr, hrC, L + L * L * L, by positivity,
    fun centre W shift ξ z hz hξ hsmall hDξ P hω hGerm ↦ ?_⟩
  let zero : Point → Fibre := fun _ ↦ 0
  let M := retainedCompactGramChange W.tube C.tube 0 shift zero ξ
  let N := retainedCompactGramChange C.tube W.tube shift 0 ξ zero
  let J := retainedCompactAmbientStructure C P
  let X := retainedCompactAmbientHamiltonian C P
  let τpre := W.tube.ambientShift ι 0
  let τcomp := C.tube.ambientShift ι shift
  let ρ := ‖tubeAmbientResidualH J X τpre z (pointJet zero z)‖
  have h0 : zero z ∈ ball (0 : Fibre) W.tube.radius := mem_ball_self W.tube.radius_pos
  have hx : ξ z ∈ ball (0 : Fibre) C.tube.radius :=
    mem_ball_zero_iff.mpr (hsmall.trans_lt hrC)
  have hNative : (fun q ↦ τpre (q, zero q)) =ᶠ[𝓝 z] fun q ↦ τcomp (q, ξ q) := by
    filter_upwards [stripClosed_mem_nhds hz, hGerm] with q hq hqMap
    have hCentre : W.tube.tube (q, (0 : Fibre)) = stripMap (W.tube.map 0) q := by
      simpa using (W.tube.stripMap_eq_tube W.tube.zero_mem_region hq).symm
    have hPoint := hCentre.trans hqMap.symm
    simpa only [τpre, τcomp, SpatialStripTube.ambientShift, zero, Prod.mk_zero_zero, add_zero]
      using congrArg ι hPoint
  have hτpre : ContDiffAt ℝ ∞ τpre (z, zero z) :=
    W.tube.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0
  have hτcomp : ContDiffAt ℝ ∞ τcomp (z, ξ z) :=
    C.tube.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D) shift hz hx
  have hResidual := retained_ambientResidual_eq_of_germ J X
    (hτpre.differentiableAt (by simp)) (hτcomp.differentiableAt (by simp))
    (show DifferentiableAt ℝ zero z from differentiableAt_const _) (hξ.differentiableAt (by simp))
    hNative
  obtain ⟨_, _, hMsize, hNsize, hReaderPre, hReaderComp⟩ :=
    hBounds centre W shift ξ z hz hξ hsmall hDξ
  have hM : ‖M z‖ ≤ L := (le_add_of_nonneg_right (norm_nonneg _)).trans hMsize
  have hN : ‖N z‖ ≤ L := (le_add_of_nonneg_right (norm_nonneg _)).trans hNsize
  have hEpre : ‖retainedCompactReaderCorrection C P W.tube 0 zero z‖ ≤ L * ρ :=
    retained_readerResidual_norm_le J X τpre z (pointJet zero z) hL.le hReaderPre
  have hEcomp : ‖retainedCompactReaderCorrection C P C.tube shift ξ z‖ ≤ L * ρ := by
    have he := retained_readerResidual_norm_le J X τcomp z (pointJet ξ z) hL.le hReaderComp
    rw [← hResidual] at he
    exact he
  have hCov (j : Fibre × Fibre × Fibre) :=
    retainedCompact_offCentre_covariance C hω P W.tube shift ξ hz hξ hx hGerm j
  constructor
  · exact retained_raw_covariance_norm_le
      (retainedCompactPairFirstJet P W.tube 0 zero z)
      (retainedCompactPairFirstJet P C.tube shift ξ z)
      (M z) (N z)
      (retainedCompactReaderCorrection C P W.tube 0 zero z)
      (retainedCompactReaderCorrection C P C.tube shift ξ z)
      (stripFibreJetField N z) hL.le (norm_nonneg _) hM hN hEpre hEcomp
      (fun j ↦ (hCov j).1)
  · exact retained_raw_covariance_norm_le
      (retainedCompactPairFirstJet P C.tube shift ξ z)
      (retainedCompactPairFirstJet P W.tube 0 zero z)
      (N z) (M z)
      (retainedCompactReaderCorrection C P C.tube shift ξ z)
      (retainedCompactReaderCorrection C P W.tube 0 zero z)
      (stripFibreJetField M z) hL.le (norm_nonneg _) hN hM hEcomp hEpre
      (fun j ↦ (hCov j).2)

end JainFirst.Pairwise.NativeRelativeContinuationSection
