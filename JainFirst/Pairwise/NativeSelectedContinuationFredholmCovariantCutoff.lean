module

public import JainFirst.Native.StripAnalysis.FibreDefect
public import JainFirst.Native.StripAnalysis.StripFibreCutoffUniform
import all JainFirst.Native.StripAnalysis.FibreDefect

/-! Localize the full covariant gauge, not its individual derivative
terms. Time-dependent gauges on compact physical Hamiltonian ends need
not have decaying derivatives: the actual Hamiltonian connection cancels
the time derivative in their CR defect before cutting off. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

theorem stripFibreCRCorrection_smul_cutoff
    (χ : Point → ℝ) (A J' S S' : Point → Endo) (z : Point)
    (hχ : DifferentiableAt ℝ χ z) (hA : DifferentiableAt ℝ A z) :
    stripFibreCRCorrection (fun q ↦ χ q • A q) J' S S' z =
      χ z • stripFibreCRCorrection A J' S S' z +
      fderiv ℝ χ z (1, 0) • A z +
      fderiv ℝ χ z (0, 1) • (J' z).comp (A z) := by
  have hD : fderiv ℝ (fun q : Point ↦ χ q • A q) z =
      χ z • fderiv ℝ A z + (fderiv ℝ χ z).smulRight (A z) :=
    (hχ.hasFDerivAt.smul hA.hasFDerivAt).fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [stripFibreCRCorrection, hD]
  module

private theorem eq_zero_off_cutoffSupport
    (χ : Point → ℝ) (A J' S S' : Point → Endo) {z : Point} (hz : z ∉ tsupport χ) :
    stripFibreCRCorrection (fun q ↦ χ q • A q) J' S S' z = 0 := by
  let B (q : Point) := χ q • A q
  have hsub : tsupport B ⊆ tsupport χ := closure_mono fun p hp hzero ↦
    hp (by change χ p • A p = 0; rw [hzero, zero_smul])
  have hn : z ∉ tsupport B := fun h ↦ hz (hsub h)
  change stripFibreCRCorrection B J' S S' z = 0
  rw [stripFibreCRCorrection, image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn]
  simp

/-- An already cancelling covariant defect and bounded real gauges give a
localized exponentially decaying value defect. No bound of the form
`‖D A‖ ≤ C exp(-r|s|)` is needed for the uncut time-dependent gauge. -/
theorem memLp_and_expDecay_of_localCovariantCutoff
    (χ : Point → ℝ) (A J' S S' : Point → Endo) {U : Set Point}
    (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hB : ContDiffOn ℝ 1 (fun z ↦ χ z • A z) Floer.openStrip)
    (hJ' : ContinuousOn J' Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (hS' : ContinuousOn S' Floer.openStrip)
    {B C K L r : ℝ} (hB₀ : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hr : 0 < r)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ K * Real.exp (-r * |z.1|))
    (hAB : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ B)
    (hJB : ∀ z ∈ U ∩ Floer.openStrip, ‖J' z‖ ≤ L)
    (hDef : ∀ z ∈ U ∩ Floer.openStrip,
      ‖stripFibreCRCorrection A J' S S' z‖ ≤ C * Real.exp (-r * |z.1|)) :
    MemLp (stripFibreCRCorrection (fun z ↦ χ z • A z) J' S S') ∞ ν ∧
      ∀ᵐ z ∂ν, ‖stripFibreCRCorrection (fun z ↦ χ z • A z) J' S S' z‖ ≤
        (C + K * B + K * (L * B)) * Real.exp (-r * |z.1|) := by
  let Aχ (z : Point) := χ z • A z
  let D := stripFibreCRCorrection Aχ J' S S'
  let Q := C + K * B + K * (L * B)
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hd : ContinuousOn D Floer.openStrip := by
    have h' := (hB.fderiv_of_isOpen (m := 0) hopen (by norm_num)).continuousOn
    have hs := h'.clm_apply (continuousOn_const (c := ((1, 0) : Point)))
    have ht := h'.clm_apply (continuousOn_const (c := ((0, 1) : Point)))
    exact (((hS'.clm_comp hB.continuousOn).sub (hB.continuousOn.clm_comp hS)).add hs).add
      (hJ'.clm_comp ht)
  have hDecay (z : Point) (hz : z ∈ Floer.openStrip) : ‖D z‖ ≤ Q * Real.exp (-r * |z.1|) := by
    by_cases hzU : z ∈ U
    · have hA' := ((hA z ⟨hzU, Ioo_subset_Icc_self hz⟩).contDiffAt
        (inter_mem (hU.mem_nhds hzU) (Filter.mem_of_superset (hopen.mem_nhds hz)
          fun _ hw ↦ Ioo_subset_Icc_self hw))).differentiableAt (by simp)
      rw [show D z = _ from stripFibreCRCorrection_smul_cutoff χ A J' S S' z
        (hχ.differentiable (by simp) z) hA']
      have hx (v : Point) (hv : ‖v‖ ≤ 1) : |fderiv ℝ χ z v| ≤ K * Real.exp (-r * |z.1|) := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ χ z).le_opNorm v).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hχD z hz))
      have h₀ : ‖χ z • stripFibreCRCorrection A J' S S' z‖ ≤ C * Real.exp (-r * |z.1|) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχB z hz)).trans (hDef z ⟨hzU, hz⟩)
      have h₁ : ‖fderiv ℝ χ z (1,0) • A z‖ ≤ (K * Real.exp (-r * |z.1|)) * B := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hx _ (by norm_num [Prod.norm_def])) (hAB z ⟨hzU, hz⟩)
          (norm_nonneg _) (by positivity)
      have h₂ : ‖fderiv ℝ χ z (0,1) • (J' z).comp (A z)‖ ≤
          (K * Real.exp (-r * |z.1|)) * (L * B) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hx _ (by norm_num [Prod.norm_def]))
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hJB z ⟨hzU, hz⟩) (hAB z ⟨hzU, hz⟩) (norm_nonneg _) hL))
          (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂).trans_eq ?_)
      dsimp [Q]
      ring
    · rw [show D z = 0 from eq_zero_off_cutoffSupport χ A J' S S' (fun h ↦ hzU (hχU h)), norm_zero]
      dsimp [Q]
      positivity
  refine ⟨memLp_top_of_bound (hd.aestronglyMeasurable hopen.measurableSet) Q ?_, ?_⟩
  · filter_upwards [Floer.openStrip_ae] with z hz
    exact (hDecay z hz).trans (mul_le_of_le_one_right (by dsimp [Q]; positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _))))
  · exact Floer.openStrip_ae.mono hDecay

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
