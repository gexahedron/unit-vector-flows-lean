module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseFredholmPatch
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlopeGap
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlopeCut
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseDirectionalIndex
import all JainFirst.Native.StripAnalysis.StripThreePieceCutoffs

/-! The retained family already provides the necessary Fredholm models on
the actual original trace planes: the two signed directions and zero.
Using a fixed internal partition proves the entire retained growing path
Fredholm, without any further spectral choice or change of weight. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Matrix.Norms.Operator Topology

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
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixed_cutoff_left_plateau (s : ℝ) (hs : s < -16) (i : Fin 3) :
    threeStripSourceWeight 16 i s = (if i = 0 then 1 else 0) ∧
    threeStripTargetWeight 16 i s = (if i = 0 then 1 else 0) := by
  have hLw := spliceLeftWeight_eq_one (R := 16) (by norm_num) (s := s) (by linarith)
  have hRw := spliceLeftWeight_eq_zero (R := 16) (by norm_num) (s := -s) (by linarith)
  have hLg := spliceLeftGuard_eq_one (R := 16) (by norm_num) (s := s) (by linarith)
  have hRg := spliceLeftGuard_eq_zero (R := 16) (by norm_num) (s := -s) (by linarith)
  have hM : spliceMiddleGuard 16 s = 0 := by
    unfold spliceMiddleGuard
    rw [neckCutoff_eq_zero_of_le (by norm_num : 0 < (16 : ℝ)/32)
      (show (16 : ℝ)/32 ≤ -s-3*16/8 by linarith), mul_zero]
  fin_cases i <;> simp [threeStripSourceWeight, threeStripTargetWeight, hLw, hRw, hLg, hRg, hM]

private theorem fixed_cutoff_right_plateau (s : ℝ) (hs : 16 < s) (i : Fin 3) :
    threeStripSourceWeight 16 i s = (if i = 2 then 1 else 0) ∧
    threeStripTargetWeight 16 i s = (if i = 2 then 1 else 0) := by
  have hLw := spliceLeftWeight_eq_zero (R := 16) (by norm_num) (s := s) (by linarith)
  have hRw := spliceLeftWeight_eq_one (R := 16) (by norm_num) (s := -s) (by linarith)
  have hLg := spliceLeftGuard_eq_zero (R := 16) (by norm_num) (s := s) (by linarith)
  have hRg := spliceLeftGuard_eq_one (R := 16) (by norm_num) (s := -s) (by linarith)
  have hM : spliceMiddleGuard 16 s = 0 := by
    unfold spliceMiddleGuard
    rw [neckCutoff_eq_zero_of_le (by norm_num : 0 < (16 : ℝ)/32)
      (show (16 : ℝ)/32 ≤ s-3*16/8 by linarith), zero_mul]
  fin_cases i <;> simp [threeStripSourceWeight, threeStripTargetWeight, hLw, hRw, hLg, hRg, hM]

private def fixedModelSlope (b : ℝ) (i : Fin 3) : ℝ := ![-b, 0, b] i

private theorem fixed_cutoff_compatible_with_slope
    (b : ℝ) (i : Fin 3) (χ : ℝ → ℝ)
    (hχL : ∀ s < -16, χ s = (if i = 0 then 1 else 0))
    (hχR : ∀ s > 16, χ s = (if i = 2 then 1 else 0))
    (s : ℝ) (hs : 16 < |s|) :
    deriv χ s = 0 ∧ (fixedModelSlope b i - scalarStripCrossing b s) * χ s = 0 := by
  by_cases hs₀ : 0 ≤ s
  · rw [abs_of_nonneg hs₀] at hs
    have hc : χ =ᶠ[𝓝 s] (fun _ : ℝ ↦ if i = 2 then 1 else 0) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact hχR t ht
    refine ⟨hc.deriv_eq.trans (deriv_const _ _), ?_⟩
    rw [hχR s hs, scalarStripCrossing_right b (by linarith)]
    fin_cases i <;> simp [fixedModelSlope]
  · rw [abs_of_neg (lt_of_not_ge hs₀)] at hs
    have hs' : s < -16 := by linarith
    have hc : χ =ᶠ[𝓝 s] (fun _ : ℝ ↦ if i = 0 then 1 else 0) := by
      filter_upwards [Iio_mem_nhds hs'] with t ht
      exact hχL t ht
    refine ⟨hc.deriv_eq.trans (deriv_const _ _), ?_⟩
    rw [hχL s hs', scalarStripCrossing_left b (by linarith)]
    fin_cases i <;> simp [fixedModelSlope]

variable {D : StripData trineProductForm}
  {i o : HamiltonianChord D globalTrine globalEquators}
  {q : IsolatedStrip i o} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q δ)

local notation "Fibre" => TrineArcFibre
local notation "P" => trineSpatialPlanes L.representative.map L.transport
  (trineSpatialStripEdges L.representative)
local notation "X" => StripW1p 0 P 4
local notation "Y" => StripLp (E := Fibre) 4
local notation "Dir" => fun a : ℝ ↦ stripJetOperator 0 P 4 (stripDirectionalSymbol L.coefficient a)

/-- Two directional end models and the same zero model on the fixed
original trace carrier give Fredholmness at the smooth plateau slope. -/
theorem originalComponent_plateau_isFredholm {b : ℝ} (hb : 0 ≤ b)
    (hbR : b ≤ L.directional_radius) :
    (stripJetOperator 0 P 4 (stripPlateauWeightSymbol L.coefficient b hb)).IsFredholm := by
  classical
  let : CompleteSpace X := Submodule.topologicalClosure.completeSpace _
  let M := L.coefficient
  let E := stripPlateauWeightSymbol M b hb
  let N (i : Fin 3) := stripDirectionalSymbol M (fixedModelSlope b i)
  have hLocal (i : Fin 3) := L.directional_inverse (fixedModelSlope b i) (by
    fin_cases i <;> simp [fixedModelSlope, abs_of_nonneg hb, hbR, L.directional_radius_pos.le])
  choose Q₀ hQ₀ using fun i : Fin 3 ↦ (hLocal i).2
  obtain ⟨B,C,hB,hC,hPart,_⟩ := exists_threeStripFibreMaps
    (R := 16) (by norm_num) (fun _ ↦ P) P (fun _ ↦ univ) (fun _ ↦ isOpen_univ)
    (fun _ ↦ subset_univ _) (fun _ _ ↦ ContinuousLinearMap.id ℝ Fibre)
    (fun _ _ ↦ ContinuousLinearMap.id ℝ Fibre) (fun _ ↦ contDiffOn_const)
    (fun _ ↦ contDiffOn_const) (fun _ _ ↦ ⟨fun _ ↦ mapsTo_id _, fun _ ↦ mapsTo_id _⟩)
    (fun _ _ ↦ ⟨fun _ ↦ mapsTo_id _, fun _ ↦ mapsTo_id _⟩) (fun _ _ _ _ ↦ rfl)
    (M₀ := 1) (M₁ := 0) (M₂ := 1) (M₃ := 0)
    zero_le_one le_rfl zero_le_one le_rfl
    (fun _ _ _ ↦ ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Fibre))
    (fun _ z _ ↦ by
      have hz : fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ Fibre) z = 0 :=
        (hasFDerivAt_const _ z).fderiv
      rw [hz]
      exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (E := Point)
        (F := Fibre →L[ℝ] Fibre)).le)
    (fun _ _ _ ↦ ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Fibre))
    (fun _ z _ ↦ by
      have hz : fderiv ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ Fibre) z = 0 :=
        (hasFDerivAt_const _ z).fderiv
      rw [hz]
      exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (E := Point)
        (F := Fibre →L[ℝ] Fibre)).le) 4
  have hM : ∀ᵐ z ∂ν, ∀ v : Fibre, M z (0,v,0) = v := by
    filter_upwards [L.coefficient_literal] with z hz v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  have hEa := stripPlateauWeightSymbol_ae M b hb
  have hNa (i : Fin 3) := stripDirectionalSymbol_ae M (fixedModelSlope b i)
  refine isFredholm_of_finite_sameSource_patches (stripJetOperator 0 P 4 E)
    (fun i ↦ stripJetOperator 0 P 4 (N i)) (fun i ↦ (hLocal i).1) Q₀ hQ₀
    (fun i ↦ (C i).sourceMap 0 4) (fun i ↦ (B i).sourceMap 0 4)
    (fun i ↦ (C i).targetMap 4) (fun i ↦ (B i).targetMap 4)
    (stripFibrePartition_source C B 4 0 le_rfl hPart)
    (stripFibrePartition_target C B 4 hPart) ?_ ?_
  · intro j
    apply isCompactOperator_nativeSlope_cutoff_commutator P M (N j) E
      (fun _ ↦ fixedModelSlope b j) (scalarStripCrossing b)
      (threeStripTargetWeight 16 j) continuous_const (contDiff_scalarStripCrossing b).continuous
      (contDiff_threeStripTargetWeight 16 j) (C j) (hC j) hM (hNa j) hEa 16
    intro s hs
    obtain ⟨hd,hv⟩ := fixed_cutoff_compatible_with_slope b j (threeStripTargetWeight 16 j)
      (fun t ht ↦ (fixed_cutoff_left_plateau t ht j).2)
      (fun t ht ↦ (fixed_cutoff_right_plateau t ht j).2) s hs
    rw [hd, zero_add, ← neg_sub, neg_mul, hv, neg_zero]
  · intro j
    apply isCompactOperator_nativeSlope_cutoff_commutator P M E (N j)
      (scalarStripCrossing b) (fun _ ↦ fixedModelSlope b j)
      (threeStripSourceWeight 16 j) (contDiff_scalarStripCrossing b).continuous continuous_const
      (contDiff_threeStripSourceWeight 16 j) (B j) (hB j) hM hEa (hNa j) 16
    intro s hs
    obtain ⟨hd,hv⟩ := fixed_cutoff_compatible_with_slope b j (threeStripSourceWeight 16 j)
      (fun t ht ↦ (fixed_cutoff_left_plateau t ht j).1)
      (fun t ht ↦ (fixed_cutoff_right_plateau t ht j).1) s hs
    rw [hd, hv, add_zero]

/-- Fredholmness of the literal growing physical component along the
closed interval already selected for the exact directional models. -/
theorem originalComponent_isFredholm_on_retainedInterval {b : ℝ} (hb : 0 ≤ b)
    (hbR : b ≤ L.directional_radius) :
    (stripJetOperator b P 4 L.coefficient).IsFredholm := by
  let Xb := stripJetOperator b P 4 L.coefficient
  let E := stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol L.coefficient b)
  let B := stripJetOperator 0 P 4 (stripPlateauWeightSymbol L.coefficient b hb)
  let : CompleteSpace X := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p b P 4) := Submodule.topologicalClosure.completeSpace _
  have hM : ∀ᵐ z ∂ν, ∀ v : Fibre, L.coefficient z (0,v,0) = v := by
    filter_upwards [L.coefficient_literal] with z hz v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  have hB : B.IsFredholm := originalComponent_plateau_isFredholm L hb hbR
  have hC : IsCompactOperator (E - B) :=
    isCompactOperator_smoothWeightSymbol_sub_plateau P L.coefficient b hb
  have hE := hB.add_of_isCompactOperator hC
  have he : B + (E - B) = E := by abel
  rw [he] at hE
  have hG := stripJetOperator_smoothWeightSplice_gauge P 4 L.coefficient b hM
  change (E.comp (stripWeightGauge b 0 P 4).toContinuousLinearMap) =
    (stripWeightTargetGauge (V := Fibre) b 4).toContinuousLinearMap.comp Xb at hG
  exact (ContinuousLinearMap.isFredholm_iff_of_comp_eq (stripWeightGauge b 0 P 4)
    (stripWeightTargetGauge (V := Fibre) b 4) hG.symm).mpr hE

/-- At the literal retained radius, the directional model has only
one translation dimension, not an unspecified additional kernel. -/
theorem finrank_ker_originalComponent_directional
    (hδ : 0 ≤ δ) (hRad : L.directional_radius = δ)
    (a : ℝ) (ha : |a| ≤ δ) :
    Module.finrank ℝ (Dir a).ker = 1 := by
  let Dδ := stripJetOperator δ P 4 L.coefficient
  have hδDim : Module.finrank ℝ Dδ.ker = 1 := by
    change Module.finrank ℝ (stripJetOperator δ P 4 L.coefficient).ker = 1
    rw [original_componentJetOperator_eq_linearization L, L.component.kernel]
    exact finrank_span_singleton L.component.orbit_ne_zero
  have hδOnto : Surjective Dδ := by
    intro y
    refine ⟨L.component.inverse y, ?_⟩
    change stripJetOperator δ P 4 L.coefficient (L.component.inverse y) = y
    rw [original_componentJetOperator_eq_linearization L]
    exact DFunLike.congr_fun L.component.right_inverse y
  have hδIndex : Dδ.index = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq Dδ hδOnto).1 hδDim
  have hI := growing_index_eq_original_zero_of_retainedFredholm L hδ
    (fun b hb ↦ originalComponent_isFredholm_on_retainedInterval L hb.1 (hb.2.trans_eq hRad.symm))
  have haR : |a| ≤ L.directional_radius := ha.trans_eq hRad.symm
  have hDir := directional_index_eq_original_zero L a haR
  obtain ⟨Q,hQ⟩ := (L.directional_inverse a haR).2
  have hOnto : Surjective (Dir a) := fun y ↦ ⟨Q y, DFunLike.congr_fun hQ y⟩
  exact (ContinuousLinearMap.finrank_ker_eq_iff_index_eq (Dir a) hOnto).2
    (hDir.trans (hI.symm.trans hδIndex))

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
