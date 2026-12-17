module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseReverseDefect
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
public import JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol
import all JainFirst.Native.StripAnalysis.StripThreePieceDefect
import all JainFirst.Native.StripAnalysis.StripThreePieceFibreMaps
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.BlockF2TraceBound

/-! The inverse-frame estimate remains small after localization by the
literal three target cutoffs of the original physical splice. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.StripGluing JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "O" => Floer.openStrip
local notation "ν" => (volume.restrict O : Measure Point)

theorem tsupport_threeStripTargetWeight_subset_spatialSpliceFramePatch
    {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    Prod.fst ⁻¹' tsupport (threeStripTargetWeight R i) ⊆ spatialSpliceFramePatch R i := by
  let χ := threeStripSourceWeight R i
  have hClosed : IsClosed (χ ⁻¹' ({1} : Set ℝ)) :=
    isClosed_singleton.preimage (contDiff_threeStripSourceWeight R i).continuous
  have hSupp : tsupport (threeStripTargetWeight R i) ⊆ χ ⁻¹' ({1} : Set ℝ) :=
    closure_minimal (fun s hs ↦ threeStripSourceWeight_eq_one_of_target_nonzero hR i s hs) hClosed
  intro z hz
  have he : χ z.1 = 1 := hSupp hz
  exact tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR i
    (subset_tsupport χ (show χ z.1 ≠ 0 from fun hZero ↦ one_ne_zero (he.symm.trans hZero)))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "PField" => (Bool → ℝ → Submodule ℝ V)

/-- Target-side cut with the same maps as the original central inverse.
The local operator has ds coefficient exactly one, also after its
directional weight. At the complement of the true patch the entire
cutoff jet is exactly zero. -/
theorem norm_canonical_target_cutoff_symbol_defect
    {R : ℝ} (hR : 0 < R) (i : Fin 3)
    {P Q : PField} (c : StripFibreMap Q P)
    (C : Point → Endo)
    (hc : c.toFun = fun z ↦ threeStripTargetWeight R i z.1 • C z)
    (hC : ContDiffOn ℝ ∞ C (spatialSpliceFramePatch R i ∩ S))
    (M N : Lp Symbol ∞ ν) (a : ℝ) {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hCv : ∀ z ∈ spatialSpliceFramePatch R i ∩ O, ‖C z‖ ≤ d)
    (hN : ∀ᵐ z ∂ν, ∀ v : V, N (z + (a, 0)) (0,v,0) = v)
    (hCompare : ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
      ‖(N (z + (a, 0))).comp (stripFibreJetField C z) - (C z).comp (M z)‖ ≤ ε) :
    ∀ᵐ z ∂ν,
      ‖(N (z + (a, 0))).comp (stripFibreJetField c.toFun z) -
        (c.toFun z).comp (M z)‖ ≤ ε + (32 * cutoffDerivativeBound / R) * d := by
  let U := spatialSpliceFramePatch R i
  let χ := threeStripTargetWeight R i
  have hU := isOpen_spatialSpliceFramePatch R i
  have hχd := (contDiff_threeStripTargetWeight R i).differentiable (by simp)
  have hn : 0 ≤ 32 * cutoffDerivativeBound / R :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hR.le
  filter_upwards [hN,hCompare,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hDz hzo
  by_cases hzU : z ∈ U
  · have hC' := ((hC z ⟨hzU,Ioo_subset_Icc_self hzo⟩).contDiffAt
      (inter_mem (hU.mem_nhds hzU) (stripClosed_mem_nhds hzo))).differentiableAt (by simp)
    have hχ : |χ z.1| ≤ 1 := by
      have h := threeStripTargetWeight_mem_Icc hR i z.1
      exact (abs_of_nonneg h.1).trans_le h.2
    obtain ⟨J,K,hJK⟩ := stripSymbol_apply_of_ds (N (z + (a,0))) hz
    rw [hc]
    exact norm_cutoff_spliceSymbol_commutator_le C χ z (N (z + (a,0))) (M z) hC'
      (hχd z.1) J K hJK hn hχ (abs_deriv_threeStripTargetWeight_le hR i z.1)
      (hCv z ⟨hzU,hzo⟩) (hDz hzU)
  · have hzχ : z ∉ tsupport (fun w : Point ↦ χ w.1) := by
      intro h
      apply hzU
      apply tsupport_threeStripTargetWeight_subset_spatialSpliceFramePatch hR i
      have hSub : tsupport (fun w : Point ↦ χ w.1) ⊆
          (Prod.fst : Point → ℝ) ⁻¹' tsupport χ :=
        closure_minimal (fun _ hw ↦ subset_tsupport χ hw)
          (isClosed_closure.preimage continuous_fst)
      exact hSub h
    have hzs : z ∉ tsupport c.toFun := by
      rw [hc]
      exact fun h ↦ hzχ (cutoff_mul_tsupport_subset _ _ h)
    have hc₀ := image_eq_zero_of_notMem_tsupport hzs
    have hc₁ := fderiv_of_notMem_tsupport ℝ hzs
    have hJ : stripFibreJetField c.toFun z = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp [stripFibreJetField_apply,hc₀,hc₁]
    rw [hc₀,hJ,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,sub_zero,norm_zero]
    exact add_nonneg hε (mul_nonneg hn hd)

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
