module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePatchedProbe
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseQuantitativeWindow

/-! The exact original weighted, patched orbit columns have quantitative
diagonal physical phase response and zero crossed response, using the
canonical source cutoffs. The constants are fixed by the original compact
component tests before any neck is chosen. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem exists_phaseTest_longitudinal_radius (K : InteriorPhaseTest Fibre) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R := by
  obtain ⟨M, hM⟩ := K.compact.bddAbove_image
    (continuous_abs.comp continuous_fst).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun w hw ↦
    (hM ⟨w, hw, rfl⟩).trans (le_max_left _ _)⟩

variable {D : StripData trineProductForm}
  {i o : HamiltonianChord D globalTrine globalEquators}
  {q : IsolatedStrip i o} {δ r : ℝ}
  (L : TrineHeightIsolatedGluingData q δ)

local notation "P" => trineSpatialPlanes L.representative.map L.transport
  (trineSpatialStripEdges L.representative)

variable {Q : Bool → ℝ → Submodule ℝ Fibre}

/-- Signed physical observation density on the original component.
Its integral is one; its integral absolute mass controls the error. -/
def componentPhaseDensity (K : OriginalComponentPhase L r) (w : Point) : ℝ :=
  K.test.cutoff w * K.test.covector
    (trineSpatialNativeTranslationField L.representative L.transport w)

theorem continuous_componentPhaseDensity (K : OriginalComponentPhase L r) :
    Continuous (componentPhaseDensity L K) := by
  let g : Point → ℝ := fun w ↦ K.test.covector
    (trineSpatialNativeTranslationField L.representative L.transport w)
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hg : ContDiffOn ℝ ∞ g Floer.openStrip :=
    K.test.covector.contDiff.comp_contDiffOn
      ((contDiffOn_trineSpatialNativeTranslationField L.representative L.transport).mono
        (fun _ hw ↦ Ioo_subset_Icc_self hw))
  exact (hg.contDiff_smul_of_tsupport_subset hopen K.test.smooth.contDiffOn
    K.test.interior).continuous

theorem hasCompactSupport_componentPhaseDensity (K : OriginalComponentPhase L r) :
    HasCompactSupport (componentPhaseDensity L K) :=
  K.test.compact.mul_right

theorem integral_componentPhaseDensity (K : OriginalComponentPhase L r) :
    (∫ w, componentPhaseDensity L K w ∂ν) = 1 := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Floer.openStrip)
    (fun w hw ↦ ?_)).trans K.translation_one
  have hZero : K.test.cutoff w = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hw (K.test.interior h))
  simp [componentPhaseDensity, hZero]

/-- Passing the pointwise gauge discrepancy through the *actual* signed
normalization gives the uniform integrated physical phase discrepancy. -/
theorem abs_componentPhaseWeightedMoment_sub_one_le
    (K : OriginalComponentPhase L r) {g : Point → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : ∀ w ∈ tsupport K.test.cutoff, |g w - 1| ≤ ε) :
    |(∫ w, componentPhaseDensity L K w * g w ∂ν) - 1| ≤
      ε * ∫ w, |componentPhaseDensity L K w| ∂ν := by
  let d := componentPhaseDensity L K
  have hd := continuous_componentPhaseDensity L K
  have hc := hasCompactSupport_componentPhaseDensity L K
  have hdi : Integrable d ν := hd.integrable_of_hasCompactSupport hc
  have hgi : Integrable (fun w ↦ d w * g w) ν :=
    (hd.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hdiff : Integrable (fun w ↦ d w * (g w - 1)) ν :=
    (hd.mul (hg.sub continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hEq : (fun w ↦ d w * g w - d w) = (fun w ↦ d w * (g w - 1)) := by
    funext w
    ring
  change |(∫ w, d w * g w ∂ν) - 1| ≤ ε * ∫ w, |d w| ∂ν
  rw [← integral_componentPhaseDensity L K, ← integral_sub hgi hdi, hEq,
    ← integral_const_mul]
  calc
    |∫ w, d w * (g w - 1) ∂ν| ≤ ∫ w, |d w * (g w - 1)| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν) (fun w ↦ d w * (g w - 1)))
    _ ≤ ∫ w, ε * |d w| ∂ν := by
      apply integral_mono_ae hdiff.abs (hdi.abs.const_mul ε)
      filter_upwards with w
      by_cases hw : w ∈ tsupport K.test.cutoff
      · rw [abs_mul, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hε w hw) (abs_nonneg _)
      · have hz : d w = 0 := by
          simp [d, componentPhaseDensity, image_eq_zero_of_notMem_tsupport hw]
        simp [hz]

/-- The diagonal response of the actual left patch and its actual
left compact test, with no change to the original growing gauge. -/
theorem left_canonical_patched_phase_error
    (K : OriginalComponentPhase L r) (hδ : 0 ≤ δ)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.test.cutoff, |w.1| ≤ R)
    (e : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P ℓ) Q)
    (hα : |-δ| ≤ δ)
    (hB : ∀ z : Point, z + (ℓ, 0) ∈ tsupport K.test.cutoff →
      b.toFun z = threeStripSourceWeight ℓ 0 z.1 • e.symm.toContinuousLinearMap) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 ℓ b (directionalOrbit L (-δ) hα))
    |Real.exp (δ * ℓ) * K.test.sourceFunctional hδ ℓ e u - 1| ≤
      (δ / ℓ) * ∫ w, |componentPhaseDensity L K w| ∂ν := by
  dsimp only
  have hp (z : Point) (hz : z + (ℓ, 0) ∈ tsupport K.test.cutoff) :
      b.toFun z = e.symm.toContinuousLinearMap := by
    have hz' := hK (z + (ℓ, 0)) hz
    change |z.1 + ℓ| ≤ R at hz'
    rw [hB z hz, (sourceCutoffs_left_window hℓ hR hz').1, one_smul]
  have hRead := scaled_phase_of_patched_directionalOrbit L hδ K.test ℓ (-δ) hα e b hp
  rw [abs_of_pos hℓ] at hRead
  rw [hRead]
  exact abs_componentPhaseWeightedMoment_sub_one_le L K
    (g := fun w : Point ↦ Real.exp (δ * ℓ - δ * Real.sqrt ((w.1 - ℓ) ^ 2 + 1) + -δ * w.1))
    (by fun_prop) (fun w hw ↦ left_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))

/-- The diagonal response of the right patch with the opposite directional
gauge. It uses the same original growing δ and not a smaller weight. -/
theorem right_canonical_patched_phase_error
    (K : OriginalComponentPhase L r) (hδ : 0 ≤ δ)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.test.cutoff, |w.1| ≤ R)
    (e : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P (-ℓ)) Q)
    (hα : |δ| ≤ δ)
    (hB : ∀ z : Point, z + (-ℓ, 0) ∈ tsupport K.test.cutoff →
      b.toFun z = threeStripSourceWeight ℓ 2 z.1 • e.symm.toContinuousLinearMap) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 (-ℓ) b (directionalOrbit L δ hα))
    |Real.exp (δ * ℓ) * K.test.sourceFunctional hδ (-ℓ) e u - 1| ≤
      (δ / ℓ) * ∫ w, |componentPhaseDensity L K w| ∂ν := by
  dsimp only
  have hp (z : Point) (hz : z + (-ℓ, 0) ∈ tsupport K.test.cutoff) :
      b.toFun z = e.symm.toContinuousLinearMap := by
    have hz' := hK (z + (-ℓ, 0)) hz
    change |z.1 + -ℓ| ≤ R at hz'
    rw [← sub_eq_add_neg] at hz'
    rw [hB z hz, (sourceCutoffs_right_window hℓ hR hz').1, one_smul]
  have hRead := scaled_phase_of_patched_directionalOrbit L hδ K.test (-ℓ) δ hα e b hp
  rw [abs_neg, abs_of_pos hℓ] at hRead
  rw [hRead]
  change |(∫ w, componentPhaseDensity L K w *
    Real.exp (δ * ℓ - δ * Real.sqrt ((w.1 - -ℓ) ^ 2 + 1) + δ * w.1) ∂ν) - 1| ≤ _
  simp only [sub_neg_eq_add]
  exact abs_componentPhaseWeightedMoment_sub_one_le L K
    (g := fun w : Point ↦ Real.exp (δ * ℓ - δ * Real.sqrt ((w.1 + ℓ) ^ 2 + 1) + δ * w.1))
    (by fun_prop) (fun w hw ↦ right_diagonal_phase_factor_bound δ hδ hℓ hR (hK w hw))

/-- The actual left patch is identically zero on the fixed right phase
support. This is a true zero of the crossed entry, not an asymptotic. -/
theorem left_canonical_patched_right_phase_zero
    (K : InteriorPhaseTest Fibre) (hδ : 0 ≤ δ)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (eL eR : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P ℓ) Q)
    (hα : |-δ| ≤ δ)
    (hB : ∀ z : Point,
      b.toFun z = threeStripSourceWeight ℓ 0 z.1 • eL.symm.toContinuousLinearMap) :
    K.sourceFunctional hδ (-ℓ) eR
      (stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 ℓ b (directionalOrbit L (-δ) hα))) = 0 := by
  apply crossed_phase_of_patched_directionalOrbit_zero L hδ K ℓ (-ℓ) (-δ) hα eR b
  intro z hz
  have hz' := hK (z + (-ℓ, 0)) hz
  change |z.1 + -ℓ| ≤ R at hz'
  rw [← sub_eq_add_neg] at hz'
  rw [hB, (sourceCutoffs_right_window hℓ hR hz').2]
  exact zero_smul ℝ _

/-- Symmetric exact zero of the right patch on the left phase support. -/
theorem right_canonical_patched_left_phase_zero
    (K : InteriorPhaseTest Fibre) (hδ : 0 ≤ δ)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 2 * R ≤ ℓ)
    (hK : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R)
    (eL eR : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P (-ℓ)) Q)
    (hα : |δ| ≤ δ)
    (hB : ∀ z : Point,
      b.toFun z = threeStripSourceWeight ℓ 2 z.1 • eR.symm.toContinuousLinearMap) :
    K.sourceFunctional hδ ℓ eL
      (stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 (-ℓ) b (directionalOrbit L δ hα))) = 0 := by
  apply crossed_phase_of_patched_directionalOrbit_zero L hδ K (-ℓ) ℓ δ hα eL b
  intro z hz
  have hz' := hK (z + (ℓ, 0)) hz
  change |z.1 + ℓ| ≤ R at hz'
  rw [hB, (sourceCutoffs_left_window hℓ hR hz').2]
  exact zero_smul ℝ _

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
