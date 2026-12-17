module

public import JainFirst.Native.BlockF2FibrePartition
public import JainFirst.Native.BlockF2FibreFieldDefect
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2FibreFieldDefect
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Compact-core localization and its bounded defect

Multiplying a local smooth frame by a cutoff gives a global bounded map on
the actual trace-constrained Sobolev completion. Compact support of the cutoff
gives exponential decay of the explicit defect.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

private theorem closedStrip_isClosed : IsClosed Floer.closedStrip :=
  isClosed_Icc.preimage continuous_snd

private theorem contDiff_cutoff_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set Point} (hU : IsOpen U) {χ : Point → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχU : tsupport χ ⊆ U) {A : Point → F} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiff ℝ ∞ (fun z ↦ χ z • A z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hχ.contDiffAt.smul ((hA z hz).contDiffAt (hU.mem_nhds hz))
  · apply contDiffAt_const.congr_of_eventuallyEq
    have hz' : z ∉ tsupport χ := fun h ↦ hz (hχU h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz'] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]

private theorem hasCompactSupport_cutoff_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : Point → ℝ} (hχc : HasCompactSupport χ) (A : Point → F) :
    HasCompactSupport (fun z ↦ χ z • A z) := by
  apply hχc.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro z hz hzero
  exact hz (by change χ z • A z = 0; rw [hzero, zero_smul])

private theorem exists_bound_on_closedStrip_of_compactSupport
    {F : Type} [NormedAddCommGroup F] (f : Point → F)
    (hf : ContinuousOn f Floer.closedStrip) (hcf : HasCompactSupport f) :
    ∃ M ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hcf.inter_right closedStrip_isClosed).exists_bound_of_continuousOn
    (hf.mono inter_subset_right)
  refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
  by_cases hs : z ∈ tsupport f
  · exact (hM z ⟨hs, hz⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hs, norm_zero]
    exact le_max_right _ _

private theorem cutoff_maps_plane (χ : Point → ℝ) (A : Point → Endomorphism)
    {U : Set Point} (hχU : tsupport χ ⊆ U) (z : Point)
    (P Q : Submodule ℝ V) (hA : z ∈ U → MapsTo (A z) P Q) :
    MapsTo (χ z • A z) P Q := by
  intro v hv
  change χ z • (A z v) ∈ Q
  by_cases hz : χ z = 0
  · rw [hz, zero_smul]
    exact Q.zero_mem
  · exact Q.smul_mem _ (hA (hχU (subset_tsupport χ hz)) hv)

private theorem memLp_top_of_compactSupport_on_closedStrip
    {F : Type} [NormedAddCommGroup F] (f : Point → F)
    (hf : ContinuousOn f Floer.closedStrip) (hcf : HasCompactSupport f) :
    MemLp f ∞ μStrip := by
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hsub : Floer.openStrip ⊆ Floer.closedStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  obtain ⟨M, _, hM⟩ := exists_bound_on_closedStrip_of_compactSupport f hf hcf
  apply memLp_top_of_bound ((hf.mono hsub).aestronglyMeasurable ho.measurableSet) M
  filter_upwards [stripOpen_ae] with z hz
  exact hM z (hsub hz)

private theorem memLp_top_compact_fibreJet (D : Point → Endomorphism)
    (hD : ContDiff ℝ 1 D) (hDc : HasCompactSupport D) :
    MemLp (stripFibreJetField D) ∞ μStrip := by
  have hsize : Continuous (fun z ↦ ‖D z‖ + ‖fderiv ℝ D z‖) :=
    hD.continuous.norm.add (hD.continuous_fderiv one_ne_zero).norm
  obtain ⟨B, hB⟩ := hDc.exists_bound_of_continuousOn hsize.continuousOn
  apply memLp_top_stripFibreJetField_of_bound D hD.contDiffOn (max B 0)
  intro z _
  by_cases hz : z ∈ tsupport D
  · exact (Real.le_norm_self _).trans ((hB z hz).trans (le_max_left _ _))
  · rw [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
    simp only [ContinuousLinearMap.opNorm_zero, add_zero]
    exact le_max_right _ _

namespace BlockStripFibreMap

/-- A local smooth fibre map gives a global map between the exact strip domains
after multiplication by a subordinate smooth compactly supported cutoff. -/
def cutoff {P Q : PlaneField} (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {U : Set Point} (hU : IsOpen U)
    (hχU : tsupport χ ⊆ U) (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A U)
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (Q true s))) :
    BlockStripFibreMap P Q := by
  let D := fun z ↦ χ z • A z
  have hd := contDiff_cutoff_smul hU hχ hχU hA
  have hdc : HasCompactSupport D := hasCompactSupport_cutoff_smul hχc A
  refine ⟨D, hd.contDiffOn, memLp_top_compact_fibreJet D (hd.of_le (by simp)) hdc,
    memLp_top_of_compactSupport_on_closedStrip D hd.continuous.continuousOn hdc, fun s ↦ ?_⟩
  exact ⟨cutoff_maps_plane χ A hχU (s, 0) _ _ (hP s).1,
    cutoff_maps_plane χ A hχU (s, 1) _ _ (hP s).2⟩

theorem cutoff_toFun {P Q : PlaneField} (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {U : Set Point} (hU : IsOpen U)
    (hχU : tsupport χ ⊆ U) (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A U)
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (Q true s))) :
    (cutoff χ hχ hχc hU hχU A hA hP).toFun = fun z ↦ χ z • A z := by
  unfold cutoff
  rfl

end BlockStripFibreMap

private theorem stripFibreCRCorrection_tsupport_subset
    (A J' S S' : Point → Endomorphism) :
    tsupport (stripFibreCRCorrection A J' S S') ⊆ tsupport A := by
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra hnot
  have ha : A z = 0 := image_eq_zero_of_notMem_tsupport hnot
  have hd : fderiv ℝ A z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_fderiv_subset ℝ h))
  exact hz (by simp [stripFibreCRCorrection, ha, hd])

/-- The explicit correction for a compactly supported smooth frame map is bounded
and has an exponential decay bound in the longitudinal direction. -/
theorem memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport
    (A J' S S' : Point → Endomorphism)
    (hA : ContDiff ℝ 1 A) (hAc : HasCompactSupport A)
    (hJ' : ContinuousOn J' Floer.closedStrip)
    (hS : ContinuousOn S Floer.closedStrip) (hS' : ContinuousOn S' Floer.closedStrip) :
    MemLp (stripFibreCRCorrection A J' S S') ∞ μStrip ∧
      ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂μStrip,
        ‖stripFibreCRCorrection A J' S S' z‖ ≤ C * Real.exp (-κ * |z.1|) := by
  let C := stripFibreCRCorrection A J' S S'
  have h₀ := hA.continuous.continuousOn (s := Floer.closedStrip)
  have hd := (hA.continuous_fderiv one_ne_zero).continuousOn (s := Floer.closedStrip)
  have he₁ : ContinuousOn (fun z ↦ fderiv ℝ A z (1, 0)) Floer.closedStrip :=
    hd.clm_apply continuousOn_const
  have he₂ : ContinuousOn (fun z ↦ fderiv ℝ A z (0, 1)) Floer.closedStrip :=
    hd.clm_apply continuousOn_const
  have hC : ContinuousOn C Floer.closedStrip :=
    (((hS'.clm_comp h₀).sub (h₀.clm_comp hS)).add he₁).add (hJ'.clm_comp he₂)
  have hsub : tsupport C ⊆ tsupport A := stripFibreCRCorrection_tsupport_subset A J' S S'
  have hCc : HasCompactSupport C := hAc.of_isClosed_subset isClosed_closure hsub
  refine ⟨memLp_top_of_compactSupport_on_closedStrip C hC hCc, ?_⟩
  obtain ⟨M, hM, hbound⟩ := exists_bound_on_closedStrip_of_compactSupport C hC hCc
  obtain ⟨R, hR⟩ := hAc.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨M * Real.exp R, by positivity, 1, one_pos, ?_⟩
  filter_upwards [stripOpen_ae] with z hz
  change ‖C z‖ ≤ (M * Real.exp R) * Real.exp (-1 * |z.1|)
  by_cases hs : z ∈ tsupport C
  · have hr : |z.1| ≤ R := by simpa only [Real.norm_eq_abs] using hR z (hsub hs)
    calc ‖C z‖ ≤ M := hbound z (Ioo_subset_Icc_self hz)
      _ = M * 1 := (mul_one _).symm
      _ ≤ M * (Real.exp R * Real.exp (-1 * |z.1|)) := by
        apply mul_le_mul_of_nonneg_left _ hM
        calc 1 = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (R + -1 * |z.1|) := Real.exp_le_exp.mpr (by linarith)
          _ = _ := Real.exp_add _ _
      _ = _ := (mul_assoc _ _ _).symm
  · rw [image_eq_zero_of_notMem_tsupport hs, norm_zero]
    positivity

end JainFirst.Native.Slice.Block
