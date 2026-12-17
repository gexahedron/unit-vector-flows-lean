module

public import JainFirst.Native.StripAnalysis.FibrePartition
import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Exact localized frame maps on the literal strip

A cutoff localizes a smooth frame within the closed strip. Value and first
derivative estimates bound the resulting multiplication on the native carrier
and provide the decaying jet terms for a local parametrix.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripFibreJetField memLp_top_stripFibreJetField_of_bound stripClosed_mem_nhds
  stripOpen_ae uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private theorem contDiffOn_closedStrip_cutoff_smul
    {U : Set Point} (hU : IsOpen U) {χ : Point → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχU : tsupport χ ⊆ U) {A : Point → Endomorphism}
    (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip)) :
    ContDiffOn ℝ ∞ (fun z ↦ χ z • A z) Floer.closedStrip := by
  intro z hz
  by_cases hzU : z ∈ U
  · have hN : U ∩ Floer.closedStrip ∈ 𝓝[Floer.closedStrip] z :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)) self_mem_nhdsWithin
    exact hχ.contDiffAt.contDiffWithinAt.smul
      ((hA z ⟨hzU, hz⟩).mono_of_mem_nhdsWithin hN)
  · apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const.congr_of_eventuallyEq
    have hz' : z ∉ tsupport χ := fun h ↦ hzU (hχU h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz'] with w hw
    change χ w • A w = 0
    rw [image_eq_zero_of_notMem_tsupport hw]
    exact zero_smul ℝ (A w)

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

private theorem norm_fderiv_cutoff_mul_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (χ : Point → ℝ) (A : Point → W)
    {z : Point} (hχ : DifferentiableAt ℝ χ z) (hA : DifferentiableAt ℝ A z) :
    ‖fderiv ℝ (fun w ↦ χ w • A w) z‖ ≤
      |χ z| * ‖fderiv ℝ A z‖ + ‖fderiv ℝ χ z‖ * ‖A z‖ := by
  have hF := (hχ.hasFDerivAt.smul hA.hasFDerivAt).fderiv
  change fderiv ℝ (fun w ↦ χ w • A w) z = _ at hF
  rw [hF]
  have hs : ‖χ z • fderiv ℝ A z‖ ≤ |χ z| * ‖fderiv ℝ A z‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le (χ z) (fderiv ℝ A z)
  have hr : ‖(fderiv ℝ χ z).smulRight (A z)‖ ≤ ‖fderiv ℝ χ z‖ * ‖A z‖ :=
    (ContinuousLinearMap.norm_smulRight_apply (fderiv ℝ χ z) (A z)).le
  exact (norm_add_le (χ z • fderiv ℝ A z) ((fderiv ℝ χ z).smulRight (A z))).trans
    (add_le_add hs hr)

private theorem cutoff_mul_tsupport_subset (χ : Point → ℝ) (A : Point → Endomorphism) :
    tsupport (fun z ↦ χ z • A z) ⊆ tsupport χ := by
  apply closure_mono
  intro z hz hzero
  exact hz (by change χ z • A z = 0; rw [hzero]; exact zero_smul ℝ (A z))

/-- A smooth cutoff and bounded local frame give an actual fibre map on the
completed strip, including its first-jet and trace conditions. -/
theorem exists_stripFibreMap_cutoff
    (P Q : PlaneField) {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (Q true s)))
    {B C K κ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ K * Real.exp (-κ * |z.1|))
    (hAB : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ B)
    (hAD : ∀ z ∈ U ∩ Floer.openStrip, ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∃ F : StripFibreMap P Q, F.toFun = (fun z ↦ χ z • A z) ∧
      ∀ z ∈ Floer.openStrip, ‖F.toFun z‖ ≤ B ∧
        ‖fderiv ℝ F.toFun z‖ ≤ (C + K * B) * Real.exp (-κ * |z.1|) := by
  let D := fun z ↦ χ z • A z
  have hD : ContDiffOn ℝ ∞ D Floer.closedStrip :=
    contDiffOn_closedStrip_cutoff_smul hU hχ hχU hA
  have hDo : ContDiffOn ℝ ∞ D Floer.openStrip := hD.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hD₁ : ContDiffOn ℝ 1 D Floer.openStrip := hDo.of_le (by simp)
  have hDsize (z : Point) (hz : z ∈ Floer.openStrip) :
      ‖D z‖ ≤ B ∧ ‖fderiv ℝ D z‖ ≤ (C + K * B) * Real.exp (-κ * |z.1|) := by
    by_cases hzU : z ∈ U
    · have hzA : z ∈ U ∩ Floer.openStrip := ⟨hzU, hz⟩
      have hn := inter_mem (hU.mem_nhds hzU) (stripClosed_mem_nhds hz)
      have hAd := ((hA z ⟨hzU, Ioo_subset_Icc_self hz⟩).contDiffAt hn).differentiableAt (by simp)
      have hχd := hχ.differentiable (by simp) z
      refine ⟨?_, (norm_fderiv_cutoff_mul_le χ A hχd hAd).trans ?_⟩
      · change ‖χ z • A z‖ ≤ B
        rw [norm_smul, Real.norm_eq_abs]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (hχB _ hz))).trans (hAB _ hzA)
      · have h₁ := mul_le_mul (hχB _ hz) (hAD _ hzA) (norm_nonneg (fderiv ℝ A z)) zero_le_one
        have h₂ := mul_le_mul (hχD _ hz) (hAB _ hzA) (norm_nonneg _) (by positivity)
        simpa only [one_mul, add_mul, mul_assoc, mul_comm, mul_left_comm] using add_le_add h₁ h₂
    · have hz' : z ∉ tsupport χ := fun h ↦ hzU (hχU h)
      have hz'' : z ∉ tsupport D := fun h ↦ hz' (cutoff_mul_tsupport_subset χ A h)
      rw [image_eq_zero_of_notMem_tsupport hz'', fderiv_of_notMem_tsupport ℝ hz'']
      simp only [ContinuousLinearMap.opNorm_zero]
      exact ⟨hB, by positivity⟩
  have hDb : MemLp D ∞ μStrip := by
    apply memLp_top_of_bound
      (hDo.continuousOn.aestronglyMeasurable (isOpen_Ioo.preimage continuous_snd).measurableSet) B
    filter_upwards [stripOpen_ae] with z hz
    exact (hDsize z hz).1
  have hDj : MemLp (stripFibreJetField D) ∞ μStrip := by
    apply memLp_top_stripFibreJetField_of_bound D hD₁ (B + (C + K * B))
    intro z hz
    have he : Real.exp (-κ * |z.1|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _))
    exact add_le_add (hDsize z hz).1 ((hDsize z hz).2.trans
      (mul_le_of_le_one_right (by positivity) he))
  let F : StripFibreMap P Q := ⟨D, hD, hDj, hDb, fun s ↦
    ⟨cutoff_maps_plane χ A hχU (s, 0) _ _ (hP s).1,
      cutoff_maps_plane χ A hχU (s, 1) _ _ (hP s).2⟩⟩
  exact ⟨F, rfl, hDsize⟩

private theorem closedStrip_isClosed : IsClosed Floer.closedStrip :=
  isClosed_Icc.preimage continuous_snd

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

/-- A compact-core fibre cutoff acts on the literal strip completion under
smoothness within the closed strip, including both boundary edges. -/
theorem exists_stripFibreMap_cutoffClosed
    (P Q : PlaneField) {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (Q true s))) :
    ∃ F : StripFibreMap P Q, F.toFun = fun z ↦ χ z • A z := by
  let D := fun z ↦ χ z • A z
  have hD : ContDiffOn ℝ ∞ D Floer.closedStrip := contDiffOn_closedStrip_cutoff_smul hU hχ hχU hA
  have hD₁ : ContDiffOn ℝ 1 D Floer.closedStrip := hD.of_le (by simp)
  have hDc : HasCompactSupport D := hasCompactSupport_cutoff_smul hχc A
  have hd : ContinuousOn (fderivWithin ℝ D Floer.closedStrip) Floer.closedStrip :=
    hD₁.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
  let K := tsupport D ∩ Floer.closedStrip
  have hK : IsCompact K := hDc.inter_right closedStrip_isClosed
  have hnD : ContinuousOn (fun z ↦ ‖D z‖) Floer.closedStrip := hD.continuousOn.norm
  have hNorm : Continuous (fun T : Point →L[ℝ] Endomorphism ↦ ‖T‖) :=
    @continuous_norm (Point →L[ℝ] Endomorphism) _
  have hnD' : ContinuousOn (fun z ↦ ‖fderivWithin ℝ D Floer.closedStrip z‖) Floer.closedStrip :=
    hNorm.comp_continuousOn hd
  have hsize : ContinuousOn (fun z ↦ ‖D z‖ + ‖fderivWithin ℝ D Floer.closedStrip z‖)
      Floer.closedStrip := hnD.add hnD'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hsize.mono inter_subset_right)
  have hjet : MemLp (stripFibreJetField D) ∞ μStrip := by
    apply memLp_top_stripFibreJetField_of_bound D
      (hD₁.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)) (max B 0)
    intro z hz
    by_cases hKz : z ∈ tsupport D
    · rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
      exact (Real.le_norm_self _).trans ((hB _ ⟨hKz, Ioo_subset_Icc_self hz⟩).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hKz, fderiv_of_notMem_tsupport ℝ hKz]
      simp only [ContinuousLinearMap.opNorm_zero, add_zero]
      exact le_max_right _ _
  exact ⟨⟨D, hD, hjet, memLp_top_of_compactSupport_on_closedStrip D hD.continuousOn hDc,
    fun s ↦ ⟨cutoff_maps_plane χ A hχU (s, 0) _ _ (hP s).1,
      cutoff_maps_plane χ A hχU (s, 1) _ _ (hP s).2⟩⟩, rfl⟩

end JainFirst.Native.StripAnalysis
