module

public import JainFirst.Native.StripAnalysis.StripTailModel
public import JainFirst.Native.StripAnalysis.FibreCutoff
import JainFirst.StripCapsRadial
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.BlockF2ClosedCore

/-! The actual signed collar cutoff extends a bounded local frame and
its first jet to a smooth field on the full closed strip. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open Floer
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)

/-- The cutoff is identically zero on the initial closed part of each signed end. -/
theorem stripTailModelCutoff_eq_zero (out : Bool) (R : ℝ) {q : Point}
    (hq : signedStripTailLength out q ≤ R) :
    stripTailModelCutoff out R q = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq)

/-- The cutoff is exactly one after its unit-length transition. -/
theorem stripTailModelCutoff_eq_one (out : Bool) (R : ℝ) {q : Point}
    (hq : R+1 ≤ signedStripTailLength out q) :
    stripTailModelCutoff out R q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff support lies wholly in the stated signed collar. -/
theorem stripTailModelCutoff_tsupport_subset (out : Bool) (R : ℝ) :
    tsupport (stripTailModelCutoff out R) ⊆ {q | R ≤ signedStripTailLength out q} := by
  apply closure_minimal _ (isClosed_le continuous_const (contDiff_signedStripTailLength out).continuous)
  intro q hq
  exact le_of_not_ge fun hn ↦ hq (stripTailModelCutoff_eq_zero out R hn)

private theorem exists_bound_fderiv_stripTailModelCutoff :
    ∃ K > (0 : ℝ), ∀ (out : Bool) (R : ℝ) (q : Point),
      ‖fderiv ℝ (stripTailModelCutoff out R) q‖ ≤ K := by
  obtain ⟨K,hK,hB⟩ := exists_stripCapTransition_deriv_bound
  refine ⟨K,hK,fun out R q ↦ ?_⟩
  let h := fun q : Point ↦ signedStripTailLength out q - R
  have hD : DifferentiableAt ℝ h q :=
    (((contDiff_signedStripTailLength out).sub contDiff_const).differentiable (by simp)) q
  have hn : ‖fderiv ℝ h q‖ ≤ 1 := by
    change ‖fderiv ℝ (fun q : Point ↦ signedStripTailLength out q - R) q‖ ≤ 1
    rw [fderiv_sub_const]
    have hFst : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun v ↦ by change ‖v.1‖ ≤ 1 * ‖v‖; simpa only [one_mul] using norm_fst_le v)
    have hf : HasFDerivAt (Prod.fst : Point → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
    cases out
    · change ‖fderiv ℝ (Prod.fst : Point → ℝ) q‖ ≤ 1
      rwa [hf.fderiv]
    · change ‖fderiv ℝ (fun z : Point ↦ -z.1) q‖ ≤ 1
      have hg : HasFDerivAt (fun z : Point ↦ -z.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) q := hf.neg
      rw [hg.fderiv,norm_neg]
      exact hFst
  change ‖fderiv ℝ (Real.smoothTransition ∘ h) q‖ ≤ K
  have hS : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hT : DifferentiableAt ℝ Real.smoothTransition (h q) :=
    hS.differentiable one_ne_zero (h q)
  rw [(hT.hasFDerivAt.comp q hD.hasFDerivAt).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [← norm_deriv_eq_norm_fderiv]
  exact (mul_le_mul (hB _) hn (norm_nonneg _) hK.le).trans_eq (mul_one _)

/-- Apply the actual signed cutoff to a smooth deep frame. The zero extension
retains the known bounds on the full closed width and its open strip jets. -/
theorem exists_bounded_stripTailCutoffFrame
    (out : Bool) {start R : ℝ} (hDepth : start < R) (A : Point → Endomorphism)
    (hA : ContDiffOn ℝ ∞ A ({q | start < signedStripTailLength out q} ∩ closedStrip))
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ q ∈ openStrip, start < signedStripTailLength out q →
      ‖A q‖ + ‖fderiv ℝ A q‖ ≤ B) :
    let F := fun q ↦ stripTailModelCutoff out R q • A q
    ContDiffOn ℝ ∞ F closedStrip ∧
      (∃ C ≥ (0 : ℝ), ∀ q ∈ openStrip, ‖F q‖ + ‖fderiv ℝ F q‖ ≤ C) ∧
      (∀ q, signedStripTailLength out q ≤ R → F q = 0) ∧
      (∀ q, R+1 ≤ signedStripTailLength out q → F q = A q) := by
  let U := {q | start < signedStripTailLength out q}
  let χ := stripTailModelCutoff out R
  let F := fun q ↦ χ q • A q
  have hχ := contDiff_stripTailModelCutoff out R
  have hU : IsOpen U := isOpen_lt continuous_const (contDiff_signedStripTailLength out).continuous
  have hχU : tsupport χ ⊆ U := fun q hq ↦ hDepth.trans_le (stripTailModelCutoff_tsupport_subset out R hq)
  obtain ⟨K,hK,hKD⟩ := exists_bound_fderiv_stripTailModelCutoff
  refine ⟨contDiffOn_closedStrip_cutoff_smul hU hχ hχU hA,⟨(2+K)*B,by positivity,?_⟩,?_,?_⟩
  · intro q hq
    change ‖F q‖ + ‖fderiv ℝ F q‖ ≤ (2+K)*B
    by_cases hqU : q ∈ U
    · have hb := hBound q hq hqU
      have hAn : ‖A q‖ ≤ B := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A q))).trans hb
      have hADn : ‖fderiv ℝ A q‖ ≤ B := (le_add_of_nonneg_left (norm_nonneg (A q))).trans hb
      have hN : U ∩ closedStrip ∈ 𝓝 q := inter_mem (hU.mem_nhds hqU) (stripClosed_mem_nhds hq)
      have hAd := (hA.contDiffAt hN).differentiableAt (by simp)
      have hχabs : |χ q| ≤ 1 := by
        change |Real.smoothTransition (signedStripTailLength out q - R)| ≤ 1
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have hF : ‖F q‖ ≤ B := by
        change ‖χ q • A q‖ ≤ B
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hχabs).trans hAn
      have hFD : ‖fderiv ℝ F q‖ ≤ B + K*B :=
        (norm_fderiv_cutoff_mul_le χ A (hχ.differentiable (by simp) q) hAd).trans
          (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hχabs).trans hADn)
            (mul_le_mul (hKD out R q) hAn (norm_nonneg _) hK.le))
      exact (add_le_add hF hFD).trans_eq (by ring)
    · have hNo : q ∉ tsupport F := fun hqF ↦ hqU (hχU (cutoff_mul_tsupport_subset χ A hqF))
      rw [image_eq_zero_of_notMem_tsupport hNo,fderiv_of_notMem_tsupport ℝ hNo]
      change ‖(0 : Endomorphism)‖ + ‖(0 : Point →L[ℝ] Endomorphism)‖ ≤ _
      have hnonneg : 0 ≤ (2+K)*B := mul_nonneg (by linarith) hB
      have h₀ : ‖(0 : Endomorphism)‖ = 0 := ContinuousLinearMap.opNorm_zero
      have h₁ : ‖(0 : Point →L[ℝ] Endomorphism)‖ = 0 := ContinuousLinearMap.opNorm_zero
      exact le_of_eq_of_le ((congrArg₂ (· + ·) h₀ h₁).trans (zero_add 0)) hnonneg
  · intro q hq
    change stripTailModelCutoff out R q • A q = 0
    rw [stripTailModelCutoff_eq_zero out R hq,zero_smul]
  · intro q hq
    change stripTailModelCutoff out R q • A q = A q
    rw [stripTailModelCutoff_eq_one out R hq,one_smul]

/-- A bounded smooth target factor on the same deep collar gives an
essentially bounded multiplier after the exact signed cutoff. -/
theorem memLp_top_stripTailCutoffFrame
    (out : Bool) {start R : ℝ} (hDepth : start < R) (A : Point → Endomorphism)
    (hA : ContDiffOn ℝ ∞ A ({q | start < signedStripTailLength out q} ∩ closedStrip))
    {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ q ∈ openStrip, start < signedStripTailLength out q → ‖A q‖ ≤ B) :
    MemLp (fun q ↦ stripTailModelCutoff out R q • A q) ∞ (volume.restrict openStrip) := by
  let U := {q | start < signedStripTailLength out q}
  let χ := stripTailModelCutoff out R
  have hU : IsOpen U := isOpen_lt continuous_const (contDiff_signedStripTailLength out).continuous
  have hχU : tsupport χ ⊆ U := fun q hq ↦ hDepth.trans_le (stripTailModelCutoff_tsupport_subset out R hq)
  have hF := contDiffOn_closedStrip_cutoff_smul hU (contDiff_stripTailModelCutoff out R) hχU hA
  have hCont : ContinuousOn (fun q ↦ χ q • A q) openStrip :=
    hF.continuousOn.mono fun _ hq ↦ Ioo_subset_Icc_self hq
  have hO : MeasurableSet openStrip :=
    (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : Point → ℝ))).measurableSet
  apply memLp_top_of_bound (hCont.aestronglyMeasurable hO) B
  filter_upwards [ae_restrict_mem hO] with q hq
  by_cases hqU : q ∈ U
  · change ‖Real.smoothTransition (signedStripTailLength out q - R) • A q‖ ≤ B
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hBound q hq hqU)
  · have hχ : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun hq' ↦ hqU (hχU hq'))
    change ‖χ q • A q‖ ≤ B
    rw [hχ,zero_smul,ContinuousLinearMap.opNorm_zero]
    exact hB

/-- Multiplying by the actual collar cutoff preserves the same trace condition
wherever the frame is active. -/
theorem stripTailCutoffFrame_maps_plane (out : Bool) (R : ℝ)
    (A : Point → Endomorphism) (q : Point) (P Q : Submodule ℝ V)
    (hA : R ≤ signedStripTailLength out q → MapsTo (A q) P Q) :
    MapsTo (stripTailModelCutoff out R q • A q) P Q :=
  cutoff_maps_plane (stripTailModelCutoff out R) A
    (stripTailModelCutoff_tsupport_subset out R) q P Q hA

end JainFirst.Native.StripAnalysis
