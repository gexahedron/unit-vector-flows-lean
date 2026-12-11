module

public import JainFirst.Pairwise.NativeRetainedCompactHalfStripRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Native.BlockF2FibreFieldTransport
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual compact off-centre covariance with the original Hamiltonian

Both ambient coefficients are constructed using the original retained
readout's normalization. The true Hamiltonian is never set to zero. The
native tube frames derive the two physical variation identities, their
mutual inverses, and the equality of vertical ranges.

The covariance formula retains both derivatives of the Gram readers
applied to the same actual, possibly nonzero, physical residual. It
differentiates the complete nonlinear pair residual in all three raw
jet slots. No off-centre coefficient comparison, zero equation, inverse,
uniform frame bound, or completed-operator estimate is an assumption.

This is an uncompiled source candidate. The full raw derivative is not
yet a uniform smallness estimate; the finite readout bounds and the
subsequent completed current-neck operator remain separate attachments.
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
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripFibreJetField_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000

private local instance retainedCovarianceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → R²)
local notation "Ambient" => (D → Vec3)
local notation "I" => sphereProductModel D
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

section NativeFrames

variable {δ : ℝ} {planes₀ planes₁ : Bool → ℝ → Submodule ℝ (D → R²)}

/-- The actual change between two native tube readouts, at their displayed
source shifts and displacement fields. Its definition makes no assertion
that two independently chosen tubes represent the same physical point. -/
def retainedCompactGramChange
    (S₀ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (S₁ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₁)
    (shift₀ shift₁ : ℝ) (ξ₀ ξ₁ : Point → Fibre) (z : Point) : Fibre →L[ℝ] Fibre :=
  (cobordismFixedBoundary_smoothLeftInverse
    (vertical (S₀.ambientShift ι shift₀) z (ξ₀ z))).comp
      (vertical (S₁.ambientShift ι shift₁) z (ξ₁ z))

/-- The derivative of the complete actual native pair residual in three
independent raw jet slots. In particular the derivative of the principal
coefficient times the current transverse derivative is retained. -/
def retainedCompactPairFirstJet
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
    (A : StripData form)
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (shift : ℝ) (ξ : Point → Fibre) (z : Point) : (Fibre × Fibre × Fibre) →L[ℝ] Fibre :=
  fderiv ℝ (coefficientJetResidual
    (fun p : Point × Fibre ↦ S.pairPrincipalInFrame A p.1 p.2)
    (fun p : Point × Fibre ↦ S.pairZerothResidualInFrame A p.1 p.2)
    (z + (shift, 0))) (pointJet ξ z)

private theorem retained_vertical_injective
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) {x : Fibre}
    (hx : x ∈ ball (0 : Fibre) S.radius) :
    Injective (vertical (S.ambientShift ι shift) z x) := by
  intro a b hab
  rw [S.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift hz hx,
    S.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift hz hx] at hab
  exact (S.tube_frame (z + (shift, 0)) x hx).symm.injective
    ((sphereProductInclusion_isImmersion D).mfderiv_injective (by simp) _ hab)

private theorem retained_vertical_contDiffAt
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ Floer.openStrip)
    (hξ : ContDiffAt ℝ ∞ ξ z) (hx : ξ z ∈ ball (0 : Fibre) S.radius) :
    ContDiffAt ℝ ∞ (fun q ↦ vertical (S.ambientShift ι shift) q (ξ q)) z := by
  let τ := S.ambientShift ι shift
  have hτ : ContDiffAt ℝ ∞ τ (z, ξ z) :=
    S.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D) shift hz hx
  have hArg : ContDiffAt ℝ ∞ (fun q : Point ↦ (q, ξ q)) z :=
    contDiffAt_id.prodMk hξ
  have hD : ContDiffAt ℝ ∞ (fun q : Point ↦ fderiv ℝ τ (q, ξ q)) z :=
    (hτ.fderiv_right (m := ∞) (by simp)).comp z hArg
  have hExpr : ContDiffAt ℝ ∞ (fun q : Point ↦
      (fderiv ℝ τ (q, ξ q)).comp (ContinuousLinearMap.inr ℝ Point Fibre)) z :=
    hD.clm_comp contDiffAt_const
  have hNear : ∀ᶠ p in 𝓝 (z, ξ z), DifferentiableAt ℝ τ p :=
    (hτ.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hEq : (fun q : Point ↦ vertical τ q (ξ q)) =ᶠ[𝓝 z]
      fun q ↦ (fderiv ℝ τ (q, ξ q)).comp (ContinuousLinearMap.inr ℝ Point Fibre) := by
    filter_upwards [hArg.continuousAt.tendsto.eventually hNear] with q hq
    exact vertical_eq_comp_inr hq
  exact hExpr.congr_of_eventuallyEq hEq

/-- Smoothness is local in the actual original fibre balls. No global
extension or completed coordinate state is supplied as an input. -/
theorem retainedCompactGramChange_contDiffAt
    (S₀ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (S₁ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₁)
    (shift₀ shift₁ : ℝ) (ξ₀ ξ₁ : Point → Fibre) {z : Point}
    (hz : z ∈ Floer.openStrip)
    (hξ₀ : ContDiffAt ℝ ∞ ξ₀ z) (hξ₁ : ContDiffAt ℝ ∞ ξ₁ z)
    (hx₀ : ξ₀ z ∈ ball (0 : Fibre) S₀.radius)
    (hx₁ : ξ₁ z ∈ ball (0 : Fibre) S₁.radius) :
    ContDiffAt ℝ ∞ (retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁) z := by
  have hV₀ := retained_vertical_contDiffAt S₀ shift₀ ξ₀ hz hξ₀ hx₀
  have hV₁ := retained_vertical_contDiffAt S₁ shift₁ ξ₁ hz hξ₁ hx₁
  have hReader : ContDiffAt ℝ ∞
      (fun q ↦ cobordismFixedBoundary_smoothLeftInverse
        (vertical (S₀.ambientShift ι shift₀) q (ξ₀ q))) z :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.contDiffAt
      (isOpen_injective_frames.mem_nhds
        (retained_vertical_injective S₀ shift₀ hz hx₀))).comp z hV₀
  exact hReader.clm_comp hV₁

/-- At one literal physical point, the Gram changes are the actual native
frame changes. This derives both physical variation identities and both
inverse identities; it assumes no equality of ambient extensions. -/
theorem retainedCompactGramChange_compatibility
    (S₀ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (S₁ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₁)
    (shift₀ shift₁ : ℝ) (ξ₀ ξ₁ : Point → Fibre) {z : Point}
    (hz : z ∈ Floer.openStrip)
    (hx₀ : ξ₀ z ∈ ball (0 : Fibre) S₀.radius)
    (hx₁ : ξ₁ z ∈ ball (0 : Fibre) S₁.radius)
    (hPoint : S₀.tube (z + (shift₀, 0), ξ₀ z) =
      S₁.tube (z + (shift₁, 0), ξ₁ z)) (a : Fibre) :
    let M := retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁
    let N := retainedCompactGramChange S₁ S₀ shift₁ shift₀ ξ₁ ξ₀
    vertical (S₁.ambientShift ι shift₁) z (ξ₁ z) (N z a) =
      vertical (S₀.ambientShift ι shift₀) z (ξ₀ z) a ∧
    vertical (S₀.ambientShift ι shift₀) z (ξ₀ z) (M z a) =
      vertical (S₁.ambientShift ι shift₁) z (ξ₁ z) a ∧
    M z (N z a) = a ∧ N z (M z a) = a := by
  let F₀ : Fibre ≃L[ℝ] Fibre := S₀.tube_frame (z + (shift₀, 0)) (ξ₀ z) hx₀
  let F₁ : Fibre ≃L[ℝ] Fibre := S₁.tube_frame (z + (shift₁, 0)) (ξ₁ z) hx₁
  let M := retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁
  let N := retainedCompactGramChange S₁ S₀ shift₁ shift₀ ξ₁ ξ₀
  have hi (y : Target) : Injective (mfderiv I 𝓘(ℝ, Ambient) ι y) :=
    (sphereProductInclusion_isImmersion D).mfderiv_injective (by simp) y
  have hM (b : Fibre) : M z b = F₀ (F₁.symm b) := by
    change cobordismFixedBoundary_smoothLeftInverse
      (vertical (S₀.ambientShift ι shift₀) z (ξ₀ z))
      (vertical (S₁.ambientShift ι shift₁) z (ξ₁ z) b) = _
    rw [S₁.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift₁ hz hx₁]
    rw [← hPoint]
    exact S₀.ambientShift_reader_frame ι (sphereProductInclusion_contMDiff D) hi
      shift₀ hz hx₀ (F₁.symm b)
  have hN (b : Fibre) : N z b = F₁ (F₀.symm b) := by
    change cobordismFixedBoundary_smoothLeftInverse
      (vertical (S₁.ambientShift ι shift₁) z (ξ₁ z))
      (vertical (S₀.ambientShift ι shift₀) z (ξ₀ z) b) = _
    rw [S₀.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift₀ hz hx₀]
    rw [hPoint]
    exact S₁.ambientShift_reader_frame ι (sphereProductInclusion_contMDiff D) hi
      shift₁ hz hx₁ (F₀.symm b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hN, S₁.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift₁ hz hx₁,
      S₀.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift₀ hz hx₀]
    change mfderiv I 𝓘(ℝ, Ambient) ι _ (F₁.symm (F₁ (F₀.symm a))) =
      mfderiv I 𝓘(ℝ, Ambient) ι _ (F₀.symm a)
    rw [F₁.symm_apply_apply, hPoint]
  · rw [hM, S₀.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift₀ hz hx₀,
      S₁.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift₁ hz hx₁]
    change mfderiv I 𝓘(ℝ, Ambient) ι _ (F₀.symm (F₀ (F₁.symm a))) =
      mfderiv I 𝓘(ℝ, Ambient) ι _ (F₁.symm a)
    rw [F₀.symm_apply_apply, hPoint]
  · rw [hM, hN, F₁.symm_apply_apply, F₀.apply_symm_apply]
  · rw [hN, hM, F₀.symm_apply_apply, F₁.apply_symm_apply]

end NativeFrames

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
  {δ Rcut : ℝ} (C : FixedSphereProductReadout j₀ j₁ v δ Rcut)

/-- The true endpoint complex structure extended by the normalization
already retained in C. -/
def retainedCompactAmbientStructure (A : StripData form) : (ℝ × Ambient) → Ambient →L[ℝ] Ambient :=
  spatialAmbientStructure ι C.normalize A.complexStructure

/-- The true endpoint Hamiltonian field through that same normalization.
The zero in the auxiliary length slot does not set the Hamiltonian to zero. -/
def retainedCompactAmbientHamiltonian (A : StripData form) (q : ℝ × Ambient) : Ambient :=
  continuationSpatialAmbientHamiltonian (form := form) ι C.normalize
    (ContinuationData.ofStripData A).hamiltonian ((0, q.1), q.2)

/-- The reader derivative acts on the actual physical residual at all
three original state-jet slots. -/
def retainedCompactReaderCorrection (A : StripData form)
    {planes : Bool → ℝ → Submodule ℝ (D → R²)}
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
    (shift : ℝ) (ξ : Point → Fibre) (z : Point) : Fibre →L[ℝ] Fibre :=
  tubeReaderResidualCoefficient (retainedCompactAmbientStructure C A)
    (retainedCompactAmbientHamiltonian C A) (S.ambientShift ι shift) z (pointJet ξ z)

private theorem retained_inclusion_eq :
    (incl : Target → Ambient) = ι := by
  rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]

/-- Both actual ambient coefficients are smooth at every physical point.
The symplectic nondegeneracy is structural and is not a residual or inverse
hypothesis. -/
theorem retainedCompactAmbientData_contDiffAt (hω : form.IsNondegenerate)
    (A : StripData form) (t : ℝ) (y : Target) :
    ContDiffAt ℝ ∞ (retainedCompactAmbientStructure C A) (t, ι y) ∧
      ContDiffAt ℝ ∞ (retainedCompactAmbientHamiltonian C A) (t, ι y) := by
  have hIncl (x : Target) : ι x ∈ C.ambientDomain := by
    rw [← retained_inclusion_eq]
    exact C.inclusion_mem (mem_univ x)
  have hJ := contDiffOn_spatialAmbientStructure ι C.normalize A.complexStructure
    C.ambientDomain_open (sphereProductInclusion_contMDiff D) C.normalize_smooth
  have hX := contDiffOn_continuationSpatialAmbientHamiltonian
    ι C.normalize hω (sphereProductInclusion_contMDiff D) C.normalize_smooth
    (ContinuationData.ofStripData A).hamiltonian
  refine ⟨hJ.contDiffAt ((isOpen_univ.prod C.ambientDomain_open).mem_nhds
    ⟨mem_univ _, hIncl y⟩), ?_⟩
  have hXat := hX.contDiffAt ((isOpen_univ.prod C.ambientDomain_open).mem_nhds
    (show (((0, t), ι y) : Point × Ambient) ∈ univ ×ˢ C.ambientDomain from
      ⟨mem_univ _, hIncl y⟩))
  exact hXat.comp (t, ι y) ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

/-- On every original tube ball, the nonlinear ambient readout is exactly
the actual Hamiltonian pair residual. No equation at the displaced state
is used, and no ambient extension is identified by choice. -/
theorem retainedCompact_tubeResidual_eq_pair
    (A : StripData form)
    {planes : Bool → ℝ → Submodule ℝ (D → R²)}
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) (x xs xt : Fibre)
    (hx : x ∈ ball (0 : Fibre) S.radius) :
    tubeResidualH (retainedCompactAmbientStructure C A) (retainedCompactAmbientHamiltonian C A)
        (S.ambientShift ι shift) z (x, xs, xt) =
      xs + S.pairPrincipalInFrame A (z + (shift, 0)) x xt +
        S.pairZerothResidualInFrame A (z + (shift, 0)) x := by
  have hi (y : Target) : Injective (mfderiv I 𝓘(ℝ, Ambient) ι y) :=
    (sphereProductInclusion_isImmersion D).mfderiv_injective (by simp) y
  have hDom : MapsTo ι univ C.ambientDomain := by
    rw [← retained_inclusion_eq]
    exact C.inclusion_mem
  have hLeft : LeftInverse C.normalize ι := by
    rw [← retained_inclusion_eq]
    exact C.normalize_leftInverse
  apply S.tubeResidualH_ambientShift_eq_pair ι (sphereProductInclusion_contMDiff D) hi
    A (retainedCompactAmbientStructure C A) (retainedCompactAmbientHamiltonian C A)
    (spatialAmbientStructure_apply_inclusion ι C.normalize A.complexStructure
      C.ambientDomain_open (sphereProductInclusion_contMDiff D)
      C.normalize_smooth hDom hLeft) _ shift hz x xs xt hx
  intro t y
  exact continuationSpatialAmbientHamiltonian_apply_inclusion
    ι C.normalize (ContinuationData.ofStripData A).hamiltonian hLeft (0, t) y

private theorem retained_pairFirstJet_eq_ambient
    (A : StripData form)
    {planes : Bool → ℝ → Submodule ℝ (D → R²)}
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ Floer.openStrip)
    (hx : ξ z ∈ ball (0 : Fibre) S.radius) :
    retainedCompactPairFirstJet A S shift ξ z =
      fderiv ℝ (tubeResidualH (retainedCompactAmbientStructure C A)
        (retainedCompactAmbientHamiltonian C A) (S.ambientShift ι shift) z) (pointJet ξ z) := by
  have hBall : ∀ᶠ q : Fibre × Fibre × Fibre in 𝓝 (pointJet ξ z),
      q.1 ∈ ball (0 : Fibre) S.radius :=
    (continuous_fst.tendsto (pointJet ξ z)).eventually (isOpen_ball.mem_nhds hx)
  have hEq : tubeResidualH (retainedCompactAmbientStructure C A)
      (retainedCompactAmbientHamiltonian C A) (S.ambientShift ι shift) z =ᶠ[𝓝 (pointJet ξ z)]
      coefficientJetResidual
        (fun p : Point × Fibre ↦ S.pairPrincipalInFrame A p.1 p.2)
        (fun p : Point × Fibre ↦ S.pairZerothResidualInFrame A p.1 p.2)
        (z + (shift, 0)) := by
    filter_upwards [hBall] with q hq
    exact retainedCompact_tubeResidual_eq_pair C A S shift hz q.1 q.2.1 q.2.2 hq
  exact hEq.fderiv_eq.symm

private theorem retained_pointJet_clm_apply
    {M : Point → Fibre →L[ℝ] Fibre} {η : Point → Fibre} {z : Point}
    (hM : DifferentiableAt ℝ M z) (hη : DifferentiableAt ℝ η z) :
    pointJet (fun q ↦ M q (η q)) z = stripFibreJetField M z (pointJet η z) := by
  have hD := (hM.hasFDerivAt.clm_apply hη.hasFDerivAt).fderiv
  simp only [pointJet, stripFibreJetField_apply, hD, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

private theorem retained_native_covariance
    (hω : form.IsNondegenerate) (A : StripData form)
    {planes₀ planes₁ : Bool → ℝ → Submodule ℝ (D → R²)}
    (S₀ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₀)
    (S₁ : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes₁)
    (shift₀ shift₁ : ℝ) (ξ₀ ξ₁ : Point → Fibre) {z : Point}
    (hz : z ∈ Floer.openStrip)
    (hξ₀ : ContDiffAt ℝ ∞ ξ₀ z) (hξ₁ : ContDiffAt ℝ ∞ ξ₁ z)
    (hx₀ : ξ₀ z ∈ ball (0 : Fibre) S₀.radius)
    (hx₁ : ξ₁ z ∈ ball (0 : Fibre) S₁.radius)
    (hGerm : (fun q ↦ S₀.tube (q + (shift₀, 0), ξ₀ q)) =ᶠ[𝓝 z]
      fun q ↦ S₁.tube (q + (shift₁, 0), ξ₁ q)) (j : Fibre × Fibre × Fibre) :
    let M := retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁
    let N := retainedCompactGramChange S₁ S₀ shift₁ shift₀ ξ₁ ξ₀
    retainedCompactPairFirstJet A S₀ shift₀ ξ₀ z j =
      M z (retainedCompactPairFirstJet A S₁ shift₁ ξ₁ z (stripFibreJetField N z j)) +
        retainedCompactReaderCorrection C A S₀ shift₀ ξ₀ z j.1 -
        M z (retainedCompactReaderCorrection C A S₁ shift₁ ξ₁ z (N z j.1)) := by
  let τ₀ := S₀.ambientShift ι shift₀
  let τ₁ := S₁.ambientShift ι shift₁
  let Jt := retainedCompactAmbientStructure C A
  let X := retainedCompactAmbientHamiltonian C A
  let M := retainedCompactGramChange S₀ S₁ shift₀ shift₁ ξ₀ ξ₁
  let N := retainedCompactGramChange S₁ S₀ shift₁ shift₀ ξ₁ ξ₀
  let η (q : Point) := j.1 + (q.1 - z.1) • j.2.1 + (q.2 - z.2) • j.2.2
  have hη : ContDiff ℝ ∞ η :=
    (contDiff_const.add ((contDiff_fst.sub contDiff_const).smul contDiff_const)).add
      ((contDiff_snd.sub contDiff_const).smul contDiff_const)
  have hFst : HasFDerivAt (fun q : Point ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hSnd : HasFDerivAt (fun q : Point ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hηD : HasFDerivAt η
      (0 + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight j.2.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight j.2.2) z := by
    simpa only [η, Pi.add_def] using
      (((hasFDerivAt_const j.1 z).add
        ((hFst.sub_const z.1).smul_const j.2.1)).add
          ((hSnd.sub_const z.2).smul_const j.2.2))
  have hηJet : pointJet η z = j := by
    change (η z, fderiv ℝ η z (1, 0), fderiv ℝ η z (0, 1)) = j
    rw [hηD.fderiv]
    change
      (j.1 + (z.1 - z.1) • j.2.1 + (z.2 - z.2) • j.2.2,
        (0 : Fibre) + (1 : ℝ) • j.2.1 + (0 : ℝ) • j.2.2,
        (0 : Fibre) + (0 : ℝ) • j.2.1 + (1 : ℝ) • j.2.2) = j
    simp only [sub_self, zero_smul, one_smul, zero_add, add_zero]
  have hN : ContDiffAt ℝ ∞ N z :=
    retainedCompactGramChange_contDiffAt S₁ S₀ shift₁ shift₀ ξ₁ ξ₀ hz hξ₁ hξ₀ hx₁ hx₀
  have hη₁ : ContDiffAt ℝ ∞ (fun q ↦ N q (η q)) z := hN.clm_apply hη.contDiffAt
  have hη₁Jet : pointJet (fun q ↦ N q (η q)) z = stripFibreJetField N z j := by
    rw [retained_pointJet_clm_apply (hN.differentiableAt (by simp))
      (hη.differentiable (by simp) z), hηJet]
  have hτ₀ : ContDiffAt ℝ ∞ τ₀ (z, ξ₀ z) :=
    S₀.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D) shift₀ hz hx₀
  have hτ₁ : ContDiffAt ℝ ∞ τ₁ (z, ξ₁ z) :=
    S₁.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D) shift₁ hz hx₁
  have hinj₀ : Injective (vertical τ₀ z (ξ₀ z)) :=
    retained_vertical_injective S₀ shift₀ hz hx₀
  have hinj₁ : Injective (vertical τ₁ z (ξ₁ z)) :=
    retained_vertical_injective S₁ shift₁ hz hx₁
  have hCompat := retainedCompactGramChange_compatibility S₀ S₁ shift₀ shift₁ ξ₀ ξ₁
    hz hx₀ hx₁ hGerm.self_of_nhds
  have hrange : LinearMap.range (vertical τ₀ z (ξ₀ z) : Fibre →ₗ[ℝ] Ambient) =
      LinearMap.range (vertical τ₁ z (ξ₁ z) : Fibre →ₗ[ℝ] Ambient) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨N z b, (hCompat b).1⟩
    · rintro ⟨b, rfl⟩
      exact ⟨M z b, (hCompat b).2.1⟩
  have hmap : (fun q ↦ τ₀ (q, ξ₀ q)) =ᶠ[𝓝 z] fun q ↦ τ₁ (q, ξ₁ q) := by
    filter_upwards [hGerm] with q hq
    exact congrArg ι hq
  have hBall₀ : ∀ᶠ q in 𝓝 z, ξ₀ q ∈ ball (0 : Fibre) S₀.radius :=
    hξ₀.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx₀)
  have hBall₁ : ∀ᶠ q in 𝓝 z, ξ₁ q ∈ ball (0 : Fibre) S₁.radius :=
    hξ₁.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx₁)
  have hvar : (fun q ↦ vertical τ₀ q (ξ₀ q) (η q)) =ᶠ[𝓝 z]
      fun q ↦ vertical τ₁ q (ξ₁ q) (N q (η q)) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz, hBall₀, hBall₁, hGerm]
      with q hq hq₀ hq₁ hqMap
    exact (retainedCompactGramChange_compatibility S₀ S₁ shift₀ shift₁ ξ₀ ξ₁
      hq hq₀ hq₁ hqMap (η q)).1.symm
  obtain ⟨hJ₀, hX₀⟩ := retainedCompactAmbientData_contDiffAt C hω A z.2
    (S₀.tube (z + (shift₀, 0), ξ₀ z))
  obtain ⟨hJ₁, hX₁⟩ := retainedCompactAmbientData_contDiffAt C hω A z.2
    (S₁.tube (z + (shift₁, 0), ξ₁ z))
  have hD₀ := ((contDiffAt_tubeResidualH (Jt := Jt) (X := X)
    (hτ₀.of_le (by simp)) (hJ₀.of_le (by simp)) (hX₀.of_le (by simp)) hinj₀
    (fderiv ℝ ξ₀ z (1, 0), fderiv ℝ ξ₀ z (0, 1))).differentiableAt (by norm_num)).hasFDerivAt
  have hD₁ := ((contDiffAt_tubeResidualH (Jt := Jt) (X := X)
    (hτ₁.of_le (by simp)) (hJ₁.of_le (by simp)) (hX₁.of_le (by simp)) hinj₁
    (fderiv ℝ ξ₁ z (1, 0), fderiv ℝ ξ₁ z (0, 1))).differentiableAt (by norm_num)).hasFDerivAt
  have h := tubeResidualH_derivative_conjugate_with_residual
    (hτ₀.of_le (by simp)) (hτ₁.of_le (by simp))
    (hξ₀.of_le (by simp)) (hξ₁.of_le (by simp))
    (hη.contDiffAt.of_le (by simp)) (hη₁.of_le (by simp))
    (hJ₀.differentiableAt (by simp)) (hX₀.differentiableAt (by simp))
    hinj₀ hinj₁ hrange hmap hvar hD₀ hD₁
  rw [hηJet, hη₁Jet] at h
  simp only [η, sub_self, zero_smul, add_zero] at h
  dsimp only
  rw [retained_pairFirstJet_eq_ambient C A S₀ shift₀ ξ₀ hz hx₀,
    retained_pairFirstJet_eq_ambient C A S₁ shift₁ ξ₁ hz hx₁]
  simpa only [retainedCompactReaderCorrection, retainedCompactGramChange,
    ContinuousLinearMap.comp_apply, M, N, Jt, X, τ₀, τ₁] using h

/-- Both complete raw-jet formulas for an actual recovered endpoint state
in the original C tube and the actual centre of the supplied preglue tube.
The local map equality is the conclusion of native half-strip recovery.
Each direction retains its own reader term and the transported opposite
reader term, without a vanishing-residual assumption. -/
theorem retainedCompact_offCentre_covariance
    (hω : form.IsNondegenerate) (A : StripData form)
    {planes : Bool → ℝ → Submodule ℝ (D → R²)}
    (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ Floer.openStrip)
    (hξ : ContDiffAt ℝ ∞ ξ z) (hx : ξ z ∈ ball (0 : Fibre) C.tube.radius)
    (hGerm : (fun q ↦ C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z]
      stripMap (S.map 0)) (j : Fibre × Fibre × Fibre) :
    let zero : Point → Fibre := fun _ ↦ 0
    let M := retainedCompactGramChange S C.tube 0 shift zero ξ
    let N := retainedCompactGramChange C.tube S shift 0 ξ zero
    retainedCompactPairFirstJet A S 0 zero z j =
      M z (retainedCompactPairFirstJet A C.tube shift ξ z (stripFibreJetField N z j)) +
        retainedCompactReaderCorrection C A S 0 zero z j.1 -
        M z (retainedCompactReaderCorrection C A C.tube shift ξ z (N z j.1)) ∧
    retainedCompactPairFirstJet A C.tube shift ξ z j =
      N z (retainedCompactPairFirstJet A S 0 zero z (stripFibreJetField M z j)) +
        retainedCompactReaderCorrection C A C.tube shift ξ z j.1 -
        N z (retainedCompactReaderCorrection C A S 0 zero z (M z j.1)) := by
  let zero : Point → Fibre := fun _ ↦ 0
  have hzero : ContDiffAt ℝ ∞ zero z := contDiffAt_const
  have h0 : zero z ∈ ball (0 : Fibre) S.radius := mem_ball_self S.radius_pos
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hNative : (fun q ↦ S.tube (q + (0, 0), zero q)) =ᶠ[𝓝 z]
      fun q ↦ C.tube.tube (q + (shift, 0), ξ q) := by
    filter_upwards [stripClosed_mem_nhds hz, hGerm] with q hq hqMap
    have hCentre : S.tube (q, (0 : Fibre)) = stripMap (S.map 0) q := by
      simpa using (S.stripMap_eq_tube S.zero_mem_region hq).symm
    simpa only [hPairZero, add_zero] using hCentre.trans hqMap.symm
  exact ⟨retained_native_covariance C hω A S C.tube 0 shift zero ξ hz hzero hξ h0 hx hNative j,
    retained_native_covariance C hω A C.tube S shift 0 ξ zero hz hξ hzero hx h0 hNative.symm j⟩

/-- At a literal continuation plateau, the raw native jet in the actual
compact preglue tube is exactly its retained full finite coefficient.
This uses the original all-displacement readbacks, not a zero equation
or a coefficient-comparison hypothesis. -/
theorem compactPreglue_pairFirstJet_eq_finite
    {K : ContinuationData form}
    {lower upper : ChordInterval → Set (D → UnitSphere)}
    {lowerBrane upperBrane : ChordInterval →
      BraneData (sphereProductModel D) (D → UnitSphere)}
    {input output : C(ChordInterval, D → UnitSphere)}
    (Acoeff : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion D)
      (CompactReadoutFeature D))
    {centre : C(ChordInterval × ChordInterval, D → UnitSphere)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output Acoeff centre)
    (A : StripData form) {S : Set ℝ} (hExact : K.ExactOnStripData A S)
    (ξ : Point → Fibre) {z : Point} (hz : z ∈ Floer.openStrip) (hzS : z.1 ∈ S)
    (hx : ξ z ∈ ball (0 : Fibre) Acoeff.radius) (j : Fibre × Fibre × Fibre) :
    retainedCompactPairFirstJet A W.tube 0 ξ z j =
      spatialCoefficientFirstJet Acoeff.principal Acoeff.zeroth (W.background z)
        (ξ z) (fderiv ℝ ξ z (0, 1)) j := by
  have hmem : (W.background z, ξ z) ∈
      Acoeff.domain ×ˢ ball (0 : Fibre) Acoeff.radius :=
    ⟨Acoeff.backgroundSet_subset (W.background_mem z), hx⟩
  have hOpen : IsOpen (Acoeff.domain ×ˢ ball (0 : Fibre) Acoeff.radius) :=
    Acoeff.domain_open.prod isOpen_ball
  have hG : DifferentiableAt ℝ Acoeff.principal (W.background z, ξ z) :=
    (Acoeff.principal_smooth.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ (fun x : Fibre ↦ Acoeff.zeroth (W.background z, x)) (ξ z) :=
    ((Acoeff.zeroth_smooth.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)).comp
      (ξ z) ((differentiableAt_const (W.background z)).prodMk differentiableAt_id)
  have hBall : ∀ᶠ q : Fibre × Fibre × Fibre in 𝓝 (pointJet ξ z),
      q.1 ∈ ball (0 : Fibre) Acoeff.radius :=
    (continuous_fst.tendsto (pointJet ξ z)).eventually (isOpen_ball.mem_nhds hx)
  obtain ⟨hPrincipal, hZeroth⟩ :=
    continuation_coefficients_eq_pair_of_exact W.tube hExact hzS
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hEq : coefficientJetResidual
      (fun p : Point × Fibre ↦ W.tube.pairPrincipalInFrame A p.1 p.2)
      (fun p : Point × Fibre ↦ W.tube.pairZerothResidualInFrame A p.1 p.2)
      (z + (0, 0)) =ᶠ[𝓝 (pointJet ξ z)]
        coefficientJetResidual Acoeff.principal Acoeff.zeroth (W.background z) := by
    filter_upwards [hBall] with q hq
    simp only [coefficientJetResidual, hPairZero, add_zero]
    rw [W.principal_native z hz q.1 hq, W.zeroth_native z hz q.1 hq,
      hPrincipal, hZeroth]
  change fderiv ℝ (coefficientJetResidual
    (fun p : Point × Fibre ↦ W.tube.pairPrincipalInFrame A p.1 p.2)
    (fun p : Point × Fibre ↦ W.tube.pairZerothResidualInFrame A p.1 p.2)
    (z + (0, 0))) (pointJet ξ z) j = _
  rw [hEq.fderiv_eq]
  exact fderiv_coefficientJetResidual Acoeff.principal Acoeff.zeroth (W.background z)
    (ξ z) (fderiv ℝ ξ z (1, 0)) (fderiv ℝ ξ z (0, 1)) hG hF j

end JainFirst.Pairwise.NativeRelativeContinuationSection
