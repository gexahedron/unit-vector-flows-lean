module

public import JainFirst.Native.StripAnalysis.StripThreePieceCutoffs
public import JainFirst.Native.StripAnalysis.StripFibreCutoffUniform
import all JainFirst.Native.StripAnalysis.StripThreePieceCutoffs
import all JainFirst.StripGluingSplice
import all JainFirst.Native.BlockF2TraceBound

/-! The concrete three-piece partition acts on the completed moving-plane
source and its actual target, with uniform operator norms. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block
open JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "S" => Floer.closedStrip
local notation "O" => Floer.openStrip
local notation "ν" => (volume.restrict O : Measure Point)

private theorem abs_deriv_threeStripTargetWeight_le {R : ℝ} (hR : 0 < R)
    (i : Fin 3) (s : ℝ) : |deriv (threeStripTargetWeight R i) s| ≤ 32*cutoffDerivativeBound/R := by
  let f (s : ℝ) := neckCutoff (R/16) (s+R/4)
  let g (s : ℝ) := neckCutoff (R/16) (-s+R/4)
  let d₀ := deriv (neckCutoff (R/16)) (s+R/4)
  let d₁ := deriv (neckCutoff (R/16)) (-s+R/4)
  have h₀ : HasDerivAt f d₀ s := by
    simpa only [f,d₀,one_mul,mul_one] using hasDerivAt_shifted_neckCutoff (R/16) 1 (R/4) s
  have h₁ : HasDerivAt g (-d₁) s := by
    simpa only [g,d₁,neg_one_mul,mul_neg,mul_one] using hasDerivAt_shifted_neckCutoff (R/16) (-1) (R/4) s
  have hD (q : ℝ) : |deriv (neckCutoff (R/16)) q| ≤ 16*cutoffDerivativeBound/R := by
    have h := abs_deriv_neckCutoff_le (R/16) q
    rw [abs_of_pos (by positivity : 0 < R/16)] at h
    convert h using 1; field_simp
  have h : 16*cutoffDerivativeBound/R ≤ 32*cutoffDerivativeBound/R := by
    exact div_le_div_of_nonneg_right (by linarith [cutoffDerivativeBound_nonneg]) hR.le
  fin_cases i
  · change |deriv f s| ≤ _
    rw [h₀.deriv]
    exact (hD _).trans h
  · change |deriv (fun x ↦ 1-f x-g x) s| ≤ _
    have hd : deriv (fun x : ℝ ↦ 1-f x-g x) s = (0-d₀)-(-d₁) :=
      (((hasDerivAt_const s (1 : ℝ)).sub h₀).sub h₁).deriv
    rw [hd,zero_sub,sub_neg_eq_add]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact (add_le_add (hD _) (hD _)).trans_eq (by ring))
  · change |deriv g s| ≤ _
    rw [h₁.deriv,abs_neg]
    exact (hD _).trans h

private theorem tsupport_longitudinalCutoff (χ : ℝ → ℝ) :
    tsupport (fun z : Point ↦ χ z.1) ⊆ Prod.fst ⁻¹' tsupport χ :=
  closure_minimal (fun _ hz ↦ subset_tsupport χ hz) (isClosed_closure.preimage continuous_fst)

private theorem norm_fderiv_longitudinalCutoff (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (z : Point) :
    ‖fderiv ℝ (fun w : Point ↦ χ w.1) z‖ ≤ |deriv χ z.1| := by
  change ‖fderiv ℝ (χ ∘ (Prod.fst : Point → ℝ)) z‖ ≤ _
  rw [(((hχ.differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt z hasFDerivAt_fst).fderiv,
    norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)

/-- Build the actual cutoff-weighted source and target frame maps.
Their values retain the exact chosen local frames on the active pieces. -/
theorem exists_threeStripFibreMaps {R : ℝ} (hR : 1 ≤ R)
    (P : Fin 3 → PlaneField) (Q : PlaneField) (U : Fin 3 → Set Point)
    (hU : ∀ i, IsOpen (U i))
    (hSupp : ∀ i, Prod.fst ⁻¹' tsupport (threeStripSourceWeight R i) ⊆ U i)
    (B C : Fin 3 → Point → Endo)
    (hBs : ∀ i, ContDiffOn ℝ ∞ (B i) (U i ∩ S))
    (hCs : ∀ i, ContDiffOn ℝ ∞ (C i) (U i ∩ S))
    (hBmaps : ∀ i s, ((s,0) ∈ U i → MapsTo (B i (s,0)) (P i false s) (Q false s)) ∧
      ((s,1) ∈ U i → MapsTo (B i (s,1)) (P i true s) (Q true s)))
    (hCmaps : ∀ i s, ((s,0) ∈ U i → MapsTo (C i (s,0)) (Q false s) (P i false s)) ∧
      ((s,1) ∈ U i → MapsTo (C i (s,1)) (Q true s) (P i true s)))
    (hInv : ∀ i, ∀ z ∈ U i ∩ S, ∀ x, B i z (C i z x) = x)
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hBv : ∀ i, ∀ z ∈ U i ∩ O, ‖B i z‖ ≤ M₀)
    (hBd : ∀ i, ∀ z ∈ U i ∩ O, ‖fderiv ℝ (B i) z‖ ≤ M₁)
    (hCv : ∀ i, ∀ z ∈ U i ∩ O, ‖C i z‖ ≤ M₂)
    (hCd : ∀ i, ∀ z ∈ U i ∩ O, ‖fderiv ℝ (C i) z‖ ≤ M₃)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (b : ∀ i, StripFibreMap (P i) Q) (c : ∀ i, StripFibreMap Q (P i)),
      (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i z.1 • B i z) ∧
      (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight R i z.1 • C i z) ∧
      (∀ᵐ z ∂ν, ∀ v : V, ∑ i, (b i).toFun z ((c i).toFun z v) = v) ∧
      (∀ i, ‖(b i).sourceMap 0 p‖ ≤ M₀+M₁+(64*cutoffDerivativeBound)*M₀ ∧
        ‖(c i).targetMap p‖ ≤ M₂) := by
  have hPos : 0 < R := zero_lt_one.trans_le hR
  let a (i : Fin 3) (z : Point) := threeStripSourceWeight R i z.1
  let t (i : Fin 3) (z : Point) := threeStripTargetWeight R i z.1
  let k := 64*cutoffDerivativeBound
  have hk : 0 ≤ k := mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg
  have hTsub (i : Fin 3) : tsupport (threeStripTargetWeight R i) ⊆ tsupport (threeStripSourceWeight R i) := by
    apply closure_mono
    intro s hs
    change threeStripSourceWeight R i s ≠ 0
    rw [threeStripSourceWeight_eq_one_of_target_nonzero hPos i s hs]
    norm_num
  have ha (i : Fin 3) : ContDiff ℝ ∞ (a i) := (contDiff_threeStripSourceWeight R i).comp contDiff_fst
  have ht (i : Fin 3) : ContDiff ℝ ∞ (t i) := (contDiff_threeStripTargetWeight R i).comp contDiff_fst
  have hav (i : Fin 3) (z : Point) (_ : z ∈ O) : |a i z| ≤ 1 := by
    have h := threeStripSourceWeight_mem_Icc R i z.1
    exact (abs_of_nonneg h.1).trans_le h.2
  have htv (i : Fin 3) (z : Point) (_ : z ∈ O) : |t i z| ≤ 1 := by
    have h := threeStripTargetWeight_mem_Icc hPos i z.1
    exact (abs_of_nonneg h.1).trans_le h.2
  have had (i : Fin 3) (z : Point) (_ : z ∈ O) : ‖fderiv ℝ (a i) z‖ ≤ k :=
    (norm_fderiv_longitudinalCutoff _ (contDiff_threeStripSourceWeight R i) z).trans
      ((abs_deriv_threeStripSourceWeight_le hPos i z.1).trans (div_le_self hk hR))
  have htd (i : Fin 3) (z : Point) (_ : z ∈ O) : ‖fderiv ℝ (t i) z‖ ≤ k := by
    apply (norm_fderiv_longitudinalCutoff _ (contDiff_threeStripTargetWeight R i) z).trans
    apply (abs_deriv_threeStripTargetWeight_le hPos i z.1).trans
    exact (div_le_self (mul_nonneg (by norm_num : 0 ≤ (32 : ℝ)) cutoffDerivativeBound_nonneg) hR).trans
      (by dsimp only [k]; linarith [cutoffDerivativeBound_nonneg])
  choose b hb hbn using fun i ↦ exists_stripFibreMap_cutoff_uniform (P i) Q (hU i) (a i) (ha i)
    ((tsupport_longitudinalCutoff _).trans (hSupp i)) (B i) (hBs i) (hBmaps i)
    hM₀ hM₁ hk (hav i) (had i) (hBv i) (hBd i)
  choose c hc hcn using fun i ↦ exists_stripFibreMap_cutoff_uniform Q (P i) (hU i) (t i) (ht i)
    ((tsupport_longitudinalCutoff _).trans ((preimage_mono (hTsub i)).trans (hSupp i)))
    (C i) (hCs i) (hCmaps i)
    hM₂ hM₃ hk (htv i) (htd i) (hCv i) (hCd i)
  refine ⟨b,c,hb,hc,?_,?_⟩
  · filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz v
    have hEach (i : Fin 3) : (b i).toFun z ((c i).toFun z v) = t i z • v := by
      rw [hb i,hc i]
      by_cases hi : t i z = 0
      · change (a i z • B i z) ((t i z • C i z) v) = t i z • v
        simp only [hi,zero_smul,zero_apply,map_zero]
      · have hzi : z ∈ U i := hSupp i (hTsub i (subset_tsupport _ hi))
        have hx := hInv i z ⟨hzi,Ioo_subset_Icc_self hz⟩ v
        have hy := threeStripSourceWeight_eq_one_of_target_nonzero hPos i z.1 hi
        simp only [a,t,hy,one_smul,smul_apply,map_smul,hx]
    simp_rw [hEach]
    rw [← Finset.sum_smul,show (∑ i, t i z) = 1 from threeStripTargetWeight_sum R z.1,one_smul]
  · intro i
    refine ⟨(b i).norm_sourceMap_le 0 p (by positivity) (fun z hz ↦ ?_),
      (c i).norm_targetMap_le p hM₂ (fun z hz ↦ (hcn i z hz).1)⟩
    exact (add_le_add (hbn i z hz).1 (hbn i z hz).2).trans_eq (by dsimp only [k]; ring)

end JainFirst.Native.StripAnalysis
