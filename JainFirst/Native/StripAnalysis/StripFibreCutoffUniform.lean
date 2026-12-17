module

public import JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2FibreFieldTransport

/-! Uniform norms for the two actual completed maps associated to a
localized moving-plane frame. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

namespace StripFibreMap

variable {P Q : Bool → ℝ → Submodule ℝ V} (F : StripFibreMap P Q)

/-- The norm of the value multiplier is bounded in the original Lp target. -/
theorem norm_targetMap_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ z ∈ Floer.openStrip, ‖F.toFun z‖ ≤ B) : ‖F.targetMap p‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [F.targetMap_ae p x, stripOpen_ae] with z h hz
  rw [h]
  exact ((F.toFun z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hF z hz) (norm_nonneg _))

/-- The norm of the map on the source uses the literal three jet slots.
The bound holds with the same constant at every weight. -/
theorem norm_sourceMap_le (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ z ∈ Floer.openStrip, ‖F.toFun z‖ + ‖fderiv ℝ F.toFun z‖ ≤ B) :
    ‖F.sourceMap δ p‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  change ‖(F.sourceMap δ p x).val‖ ≤ B * ‖x.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [stripFibreFieldTransport_ae F.toFun F.smooth F.jetBound δ P Q F.mapsPlanes p x,
    stripOpen_ae] with z h hz
  change (F.sourceMap δ p x).val z = _ at h
  rw [h]
  exact ((stripFibreJetField F.toFun z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((norm_stripFibreJetField_le F.toFun z).trans (hF z hz)) (norm_nonneg _))

end StripFibreMap

/-- A cutoff supported in an open frame patch produces an actual smooth
fibre map on both strip edges, with the exact value and jet norm bounds.
Uniform first derivatives suffice, including on the two unbounded pieces. -/
theorem exists_stripFibreMap_cutoff_uniform
    (P Q : PlaneField) {U : Set Point} (hU : IsOpen U)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (A : Point → Endo) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hP : ∀ s, ((s,0) ∈ U → MapsTo (A (s,0)) (P false s) (Q false s)) ∧
      ((s,1) ∈ U → MapsTo (A (s,1)) (P true s) (Q true s)))
    {B C k : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ k)
    (hAB : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ B)
    (hAD : ∀ z ∈ U ∩ Floer.openStrip, ‖fderiv ℝ A z‖ ≤ C) :
    ∃ F : StripFibreMap P Q, F.toFun = (fun z ↦ χ z • A z) ∧
      ∀ z ∈ Floer.openStrip, ‖F.toFun z‖ ≤ B ∧ ‖fderiv ℝ F.toFun z‖ ≤ C+k*B := by
  let D := fun z ↦ χ z • A z
  have hD := contDiffOn_closedStrip_cutoff_smul hU hχ hχU hA
  have hDo : ContDiffOn ℝ ∞ D Floer.openStrip := hD.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hDsize (z : Point) (hz : z ∈ Floer.openStrip) : ‖D z‖ ≤ B ∧ ‖fderiv ℝ D z‖ ≤ C+k*B := by
    by_cases hzU : z ∈ U
    · have hzA : z ∈ U ∩ Floer.openStrip := ⟨hzU, hz⟩
      have hn := inter_mem (hU.mem_nhds hzU) (stripClosed_mem_nhds hz)
      have hAd := ((hA z ⟨hzU, Ioo_subset_Icc_self hz⟩).contDiffAt hn).differentiableAt (by simp)
      refine ⟨?_, (norm_fderiv_cutoff_mul_le χ A (hχ.differentiable (by simp) z) hAd).trans ?_⟩
      · change ‖χ z • A z‖ ≤ B
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχB z hz)).trans (hAB z hzA)
      · exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hχB z hz)).trans (hAD z hzA))
          (mul_le_mul (hχD z hz) (hAB z hzA) (norm_nonneg _) hk)
    · have hn : z ∉ tsupport D := fun h ↦ hzU (hχU (cutoff_mul_tsupport_subset χ A h))
      rw [image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn]
      simp only [ContinuousLinearMap.opNorm_zero]
      exact ⟨hB, by positivity⟩
  have hDb : MemLp D ∞ ν := by
    apply memLp_top_of_bound
      (hDo.continuousOn.aestronglyMeasurable (isOpen_Ioo.preimage continuous_snd).measurableSet) B
    filter_upwards [stripOpen_ae] with z hz
    exact (hDsize z hz).1
  have hDj : MemLp (stripFibreJetField D) ∞ ν := by
    apply memLp_top_stripFibreJetField_of_bound D (hDo.of_le (by simp)) (B+(C+k*B))
    intro z hz
    exact add_le_add (hDsize z hz).1 (hDsize z hz).2
  exact ⟨⟨D,hD,hDj,hDb,fun s ↦
    ⟨cutoff_maps_plane χ A hχU (s,0) _ _ (hP s).1,
      cutoff_maps_plane χ A hχU (s,1) _ _ (hP s).2⟩⟩,rfl,hDsize⟩

end JainFirst.Native.StripAnalysis
