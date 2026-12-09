module

public import JainFirst.Native.BlockF2FibreCutoff
import all JainFirst.Native.BlockF2FibreCutoff
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-!
# Compact localization for frames smooth within the closed strip

The bounded jet field can be constructed from the within derivative on the
compact support. Its restriction to the open strip is the ordinary derivative
used by the literal Sobolev carrier.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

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

/-- A compact-core fibre cutoff acts on the literal strip completion under
smoothness within the closed strip, including both boundary edges. -/
theorem exists_blockStripFibreMap_cutoffClosed
    (P Q : PlaneField) {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U)
    (A : Point → Endomorphism) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (Q true s))) :
    ∃ F : BlockStripFibreMap P Q, F.toFun = fun z ↦ χ z • A z := by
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

end JainFirst.Native.Slice.Block
