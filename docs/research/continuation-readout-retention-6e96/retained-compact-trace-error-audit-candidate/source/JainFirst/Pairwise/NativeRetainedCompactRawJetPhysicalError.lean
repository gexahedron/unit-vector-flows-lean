module

public import JainFirst.Pairwise.NativeRetainedCompactRawJetError
public import JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound
import all JainFirst.Pairwise.NativeRetainedCompactReadoutUniform
import all JainFirst.Pairwise.NativeRetainedCompactOffCentreCovariance
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule

/-!
# The actual native residual controls the retained raw-jet error

On an exact endpoint plateau, the ambient Hamiltonian residual used in the
retained covariance formula is the inclusion derivative of the original
native continuation residual. The endpoint Hamiltonian is arbitrary.
Its ambient extension is the original retained normalization, whose
restriction to the target is proved to be the native Hamiltonian field.

Combining that identity with the two already derived raw-jet bounds uses
one constant before every preglue, translation, recovered field and exact
plateau. Neither reader correction is removed, and the preglue equation
is not assumed to vanish. The full selected data, weight, phase and
correction remain unchanged.

Uncompiled research source. Signed recovery/decay, completed cutoff and
trace estimates, and the final phase-sliced inverse are separate steps.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

local instance retainedPhysicalErrorExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "I" => sphereProductModel D
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance retainedPhysicalErrorFeatureJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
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

/-- At zero displacement the full ambient Hamiltonian residual is the
actual vertical image of the native pair residual. This holds without a
zero equation, a height-Hamiltonian restriction, or a new normalization. -/
private theorem retained_ambientResidual_zero_eq_vertical
    (P : StripData form)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes)
    {z : Point} (hz : z ∈ openStrip) :
    tubeAmbientResidualH (retainedCompactAmbientStructure C P)
        (retainedCompactAmbientHamiltonian C P) (S.ambientShift ι 0) z (0, 0, 0) =
      vertical (S.ambientShift ι 0) z 0 (S.pairZerothResidualInFrame P z 0) := by
  have h0 : (0 : Fibre) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  have hDom : MapsTo ι univ C.ambientDomain := by
    rw [← retained_uniform_inclusion_eq]
    exact C.inclusion_mem
  have hLeft : LeftInverse C.normalize ι := by
    rw [← retained_uniform_inclusion_eq]
    exact C.normalize_leftInverse
  let y := S.tube (z, 0)
  let B : Fibre ≃L[ℝ] Fibre := S.tube_frame z 0 h0
  let L : Fibre →L[ℝ] Ambient := mfderiv I 𝓘(ℝ, Ambient) ι y
  let a : Fibre := mfderiv 𝓘(ℝ, Point) I (fun q : Point ↦ S.tube (q, 0)) z (1, 0)
  let b : Fibre := mfderiv 𝓘(ℝ, Point) I (fun q : Point ↦ S.tube (q, 0)) z (0, 1)
  let H₀ : Fibre := chordVectorField P z.2 y
  let J : Fibre →L[ℝ] Fibre := P.complexStructure.tangentEndomorphism (z.2, y)
  have hX : retainedCompactAmbientHamiltonian C P (z.2, ι y) = L H₀ :=
    continuationSpatialAmbientHamiltonian_apply_inclusion
      ι C.normalize (ContinuationData.ofStripData P).hamiltonian hLeft (0, z.2) y
  have hJ (a : Fibre) :
      retainedCompactAmbientStructure C P (z.2, ι y) (L a) = L (J a) :=
    spatialAmbientStructure_apply_inclusion ι C.normalize P.complexStructure
      C.ambientDomain_open (sphereProductInclusion_contMDiff D)
      C.normalize_smooth hDom hLeft z.2 y a
  unfold tubeAmbientResidualH
  simp only [map_zero, add_zero]
  rw [S.horizontal_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0,
    S.horizontal_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0,
    S.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0]
  have hz0 : z + ((0, 0) : Point) = z := add_zero z
  simp only [SpatialStripTube.ambientShift, SpatialStripTube.pairZerothResidualInFrame,
    hz0, dite_eq_left h0]
  rw [hz0]
  change L a + retainedCompactAmbientStructure C P (z.2, ι y)
    (L b - retainedCompactAmbientHamiltonian C P (z.2, ι y)) =
      L (B.symm (B (a + J (b - H₀))))
  rw [ContinuousLinearEquiv.symm_apply_apply, hX, ← map_sub L b H₀, hJ,
    ← map_add L a (J (b - H₀))]

/-- The ambient residual in the covariance formula is exactly the
included native continuation residual on the original endpoint plateau.
No vanishing of the residual is used. -/
theorem retainedCompact_preglueAmbientResidual_eq_native
    (P : StripData form) (A : FixedCoefficients incl F)
    {centre : C(Square, Target)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {S : Set ℝ} (hExact : K.ExactOnStripData P S)
    {z : Point} (hz : z ∈ openStrip) (hzS : z.1 ∈ S) :
    tubeAmbientResidualH (retainedCompactAmbientStructure C P)
        (retainedCompactAmbientHamiltonian C P) (W.tube.ambientShift ι 0) z
        (pointJet (fun _ : Point ↦ (0 : Fibre)) z) =
      (show Ambient from mfderiv I 𝓘(ℝ, Ambient) incl (stripMap centre z)
        (continuationNativeResidual K centre z)) := by
  have hRead : ∀ w ∈ closedStrip, ∀ x ∈ ball (0 : Fibre) W.tube.radius,
      A.readout (stripMap W.features w, x) = ι (W.tube.tube (w, x)) := by
    intro w hw x hx
    rw [← retained_uniform_inclusion_eq]
    exact W.readout_tube w hw x (by rwa [← W.tube_radius])
  have hVertical :
      vertical (W.tube.ambientShift ι 0) z 0 =
        fiberDerivative A.readout (stripMap W.features z, 0) := by
    simpa only [Prod.mk_zero_zero, add_zero] using
      retained_uniform_shifted_vertical_eq W.tube A.readout A.readout_smooth
        (stripMap W.features) hRead 0 (Ioo_subset_Icc_self hz)
        (mem_ball_self W.tube.radius_pos)
  simp only [pointJet, fderiv_const_apply, zero_apply]
  rw [retained_ambientResidual_zero_eq_vertical C P W.tube hz, hVertical]
  have hZ := (continuation_coefficients_eq_pair_of_exact W.tube hExact hzS).2
  rw [← hZ, ← W.zeroth_native z hz 0 (mem_ball_self A.radius_pos)]
  exact NativeSelectedContinuationReadoutDraft.preglue_zeroth_vertical_eq_ambientResidual A W hz

/-- One constant controls both raw covariance errors by the actual native
residual on any exact endpoint plateau. It is chosen before the preglue,
translation, recovered field, endpoint datum and plateau. -/
theorem exists_retainedCompact_rawJet_physical_error_bound
    (A : FixedCoefficients incl F) :
    ∃ r > (0 : ℝ), r < C.tube.radius ∧ ∃ B > (0 : ℝ),
      ∀ (centre : C(Square, Target))
        (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
        (shift : ℝ) (ξ : Point → Fibre) (z : Point),
        z ∈ openStrip → ContDiffAt ℝ ∞ ξ z →
        ‖ξ z‖ ≤ r → ‖fderiv ℝ ξ z‖ ≤ 1 →
        ∀ (P : StripData form), form.IsNondegenerate →
        (fun q ↦ C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z] stripMap (W.tube.map 0) →
        ∀ (S : Set ℝ), K.ExactOnStripData P S → z.1 ∈ S →
        let zero : Point → Fibre := fun _ ↦ 0
        let M := retainedCompactGramChange W.tube C.tube 0 shift zero ξ
        let N := retainedCompactGramChange C.tube W.tube shift 0 ξ zero
        let Dpre := retainedCompactPairFirstJet P W.tube 0 zero z
        let Dcomp := retainedCompactPairFirstJet P C.tube shift ξ z
        let residual : Ambient := mfderiv I 𝓘(ℝ, Ambient) incl (stripMap centre z)
          (continuationNativeResidual K centre z)
        ‖Dpre - (M z).comp (Dcomp.comp (stripFibreJetField N z))‖ ≤ B * ‖residual‖ ∧
          ‖Dcomp - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤ B * ‖residual‖ := by
  obtain ⟨r, hr, hrC, B, hB, hBounds⟩ :=
    exists_retainedCompact_rawJet_covariance_error_bound C A
  refine ⟨r, hr, hrC, B, hB,
    fun centre W shift ξ z hz hξ hsmall hDξ P hω hGerm S hExact hzS ↦ ?_⟩
  have h := hBounds centre W shift ξ z hz hξ hsmall hDξ P hω hGerm
  dsimp only at h ⊢
  rw [retainedCompact_preglueAmbientResidual_eq_native C P A W hExact hz hzS] at h
  exact h

end JainFirst.Pairwise.NativeRelativeContinuationSection
