module

public import JainFirst.Native.StripAnalysis.StripThreePieceFibreMaps
public import JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.BlockF2TraceBound

/-! The actual localized cutoff commutators are small, including off
the chart where the localized fields and first jets are identically zero. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.StripGluing JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "PField" => (Bool → ℝ → Submodule ℝ V)
local notation "S" => Floer.closedStrip
local notation "O" => Floer.openStrip
local notation "ν" => (volume.restrict O : Measure Point)

private theorem stripSymbol_apply_of_ds (A : Symbol) (hA : ∀ v : V, A (0,v,0) = v) :
    ∃ J K : Endo, ∀ j : Jet, A j = j.2.1+J j.2.2+K j.1 := by
  let d₁ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  let d₂ := (ContinuousLinearMap.inl ℝ V (V × V))
  refine ⟨A.comp d₁,A.comp d₂,fun j ↦ ?_⟩
  have hj : (0,j.2.1,0)+(0,0,j.2.2)+(j.1,0,0) = j := by
    rcases j with ⟨z,s,t⟩
    simp
  conv_lhs => rw [← hj,map_add,map_add,hA]
  rfl

/-- A source cutoff supported in its true local chart has a small
operator commutator in the literal weighted-to-unweighted jet comparison. -/
theorem norm_threeStripSource_cutoff_symbol_defect {R : ℝ} (hR : 0 < R) (i : Fin 3)
    {P Q : PField} (b : StripFibreMap P Q) (U : Set Point) (hU : IsOpen U)
    (B : Point → Endo)
    (hb : b.toFun = fun z ↦ threeStripSourceWeight R i z.1 • B z)
    (hSupp : Prod.fst ⁻¹' tsupport (threeStripSourceWeight R i) ⊆ U)
    (hB : ContDiffOn ℝ ∞ B (U ∩ S))
    (A A₀ : Lp Symbol ∞ ν) (r : ℝ) {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 0 ≤ C) (hBv : ∀ z ∈ U ∩ O, ‖B z‖ ≤ C)
    (hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0,v,0) = v)
    (hCompare : ∀ᵐ z ∂ν, z ∈ U → ‖(A z).comp (stripFibreJetField B z) -
      (B z).comp (A₀ (z+(r,0)))‖ ≤ ε) :
    ∀ᵐ z ∂ν, ‖(A z).comp (stripFibreJetField b.toFun z) -
      (b.toFun z).comp (A₀ (z+(r,0)))‖ ≤ ε+(64*cutoffDerivativeBound/R)*C := by
  let χ := threeStripSourceWeight R i
  have hc := (contDiff_threeStripSourceWeight R i).differentiable (by simp)
  have hn : 0 ≤ 64*cutoffDerivativeBound/R :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hR.le
  filter_upwards [hA,hCompare,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hDz hzo
  by_cases hzU : z ∈ U
  · have hB' := ((hB z ⟨hzU,Ioo_subset_Icc_self hzo⟩).contDiffAt
      (inter_mem (hU.mem_nhds hzU) (stripClosed_mem_nhds hzo))).differentiableAt (by simp)
    have hχ : |χ z.1| ≤ 1 := by
      have h := threeStripSourceWeight_mem_Icc R i z.1
      exact (abs_of_nonneg h.1).trans_le h.2
    obtain ⟨J,K,hJK⟩ := stripSymbol_apply_of_ds (A z) hz
    rw [hb]
    exact norm_cutoff_spliceSymbol_commutator_le B χ z (A z) (A₀ (z+(r,0))) hB'
      (hc z.1) J K hJK hn hχ (abs_deriv_threeStripSourceWeight_le hR i z.1)
      (hBv z ⟨hzU,hzo⟩) (hDz hzU)
  · have hzχ : z ∉ tsupport (fun w : Point ↦ χ w.1) := by
      intro h
      apply hzU
      apply hSupp
      have hSub : tsupport (fun w : Point ↦ χ w.1) ⊆ (Prod.fst : Point → ℝ) ⁻¹' tsupport χ :=
        closure_minimal (fun _ hw ↦ subset_tsupport χ hw) (isClosed_closure.preimage continuous_fst)
      exact hSub h
    have hzs : z ∉ tsupport b.toFun := by
      rw [hb]
      exact fun h ↦ hzχ (cutoff_mul_tsupport_subset _ _ h)
    have hb₀ := image_eq_zero_of_notMem_tsupport hzs
    have hb₁ := fderiv_of_notMem_tsupport ℝ hzs
    have hJ : stripFibreJetField b.toFun z = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp [stripFibreJetField_apply,hb₀,hb₁]
    rw [hb₀,hJ,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,sub_zero,norm_zero]
    exact add_nonneg hε (mul_nonneg hn hC)

end JainFirst.Native.StripAnalysis
