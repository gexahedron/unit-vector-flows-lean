module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseFredholmPatch
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlopeGap
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlopeCut
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
public import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightIndex
import all JainFirst.Native.StripAnalysis.StripThreePieceCutoffs
import all JainFirst.Native.BlockF2WeightGauge

/-! The retained directional and growing weighted native indices agree
at all slopes in the certified closed interval, on the very same trace
field and symbol. The analytic input is the shared compact slope and
three-patch parametrix proof, independent of any strip geometry. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Matrix.Norms.Operator Topology

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2 JainFirst.Native.Slice.Block JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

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

variable {Fibre : Type} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre]
    [FiniteDimensional ℝ Fibre] [CompleteSpace Fibre]

variable (P : Bool → ℝ → Submodule ℝ Fibre)
    (M : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν) {δ : ℝ}

variable (hδ : 0 ≤ δ) (hM : ∀ᵐ z ∂ν, ∀ v : Fibre, M z (0,v,0) = v)
    (hDir : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm ∧
      ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 P 4,
        (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).comp Q =
          ContinuousLinearMap.id ℝ (StripLp (E := Fibre) 4))

local notation "Dom" => StripW1p 0 P 4
local notation "Y" => StripLp (E := Fibre) 4
local notation "Dir" a:max => stripJetOperator 0 P 4 (stripDirectionalSymbol M a)

include hδ hM hDir in
/-- Two directional end models and the same zero model on the fixed
original trace carrier give Fredholmness at the smooth plateau slope. -/
theorem stripPlateauWeight_isFredholm_of_full_slope_interval {b : ℝ} (hb : 0 ≤ b)
    (hbR : b ≤ δ) :
    (stripJetOperator 0 P 4 (stripPlateauWeightSymbol M b hb)).IsFredholm := by
  classical
  let : CompleteSpace Dom := Submodule.topologicalClosure.completeSpace _
  let E := stripPlateauWeightSymbol M b hb
  let N (i : Fin 3) := stripDirectionalSymbol M (fixedModelSlope b i)
  have hLocal (i : Fin 3) := hDir (fixedModelSlope b i) (by
    fin_cases i <;> simp [fixedModelSlope, abs_of_nonneg hb, hbR, hδ])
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

include hδ hM hDir in
/-- Fredholmness of the literal growing physical component along the
closed interval already selected for the exact directional models. -/
theorem stripGrowing_isFredholm_of_full_slope_interval {b : ℝ} (hb : 0 ≤ b)
    (hbR : b ≤ δ) :
    (stripJetOperator b P 4 M).IsFredholm := by
  let Xb := stripJetOperator b P 4 M
  let E := stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol M b)
  let B := stripJetOperator 0 P 4 (stripPlateauWeightSymbol M b hb)
  let : CompleteSpace Dom := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p b P 4) := Submodule.topologicalClosure.completeSpace _
  have hB : B.IsFredholm := stripPlateauWeight_isFredholm_of_full_slope_interval P M hδ hM hDir hb hbR
  have hC : IsCompactOperator (E - B) :=
    isCompactOperator_smoothWeightSymbol_sub_plateau P M b hb
  have hE := hB.add_of_isCompactOperator hC
  have he : B + (E - B) = E := by abel
  rw [he] at hE
  have hG := stripJetOperator_smoothWeightSplice_gauge P 4 M b hM
  change (E.comp (stripWeightGauge b 0 P 4).toContinuousLinearMap) =
    (stripWeightTargetGauge (V := Fibre) b 4).toContinuousLinearMap.comp Xb at hG
  exact (ContinuousLinearMap.isFredholm_iff_of_comp_eq (stripWeightGauge b 0 P 4)
    (stripWeightTargetGauge (V := Fibre) b 4) hG.symm).mpr hE

include hDir in
/-- The Fredholm index of each retained directional model is the index
of the very same component at zero directional parameter. -/
theorem directional_index_eq_zero_of_full_slope_interval (a : ℝ) (ha : |a| ≤ δ) :
    (Dir a).index = (stripJetOperator 0 P 4 M).index := by
  let T := stripJetOperator 0 P 4 M
  let V := stripGrowingValueL 0 P 4
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  apply ContinuousLinearMap.index_eq_of_segment
  intro t
  let b := (1 - (t : ℝ)) * a
  have ht₀ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hb : |b| ≤ δ := by
    change |(1 - (t : ℝ)) * a| ≤ δ
    rw [abs_mul, abs_of_nonneg ht₀]
    have ht : (1 - (t : ℝ)) * |a| ≤ |a| := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self 1 t.property.1) (abs_nonneg a)
    exact ht.trans ha
  have hAffine :
      (1 - (t : ℝ)) • Dir a + (t : ℝ) • T = Dir b := by
    rw [stripJetOperator_directional_eq_sub, stripJetOperator_directional_eq_sub]
    change (1 - (t : ℝ)) • (T - a • V) + (t : ℝ) • T = T - b • V
    dsimp only [b]
    module
  rw [hAffine]
  exact (hDir b hb).1

private theorem retained_weightCorrection_smul (b : ℝ) :
    stripWeightCorrection 0 b P 4 = b • stripWeightCorrection 0 1 P 4 := by
  ext1 x
  apply Lp.ext
  rw [smul_apply]
  filter_upwards [stripWeightCorrection_ae 0 b P 4 x,
    stripWeightCorrection_ae 0 1 P 4 x,
    Lp.coeFn_smul b (stripWeightCorrection 0 1 P 4 x)] with z hz h₁ hs
  rw [hz, hs, Pi.smul_apply, h₁]
  simp only [stripWeightLogDerivative, one_mul, smul_smul]

include hδ hM in
/-- Index transport on the original closed interval, without widening
or reselecting it. Only Fredholmness along this path remains to be
read back from the retained two-ended spectral calculation. -/
theorem growing_index_eq_zero_of_retainedFredholm
    (hFred : ∀ b : ℝ, b ∈ Icc (0 : ℝ) δ →
      (stripJetOperator b P 4 M).IsFredholm) :
    (stripJetOperator δ P 4 M).index =
      (stripJetOperator 0 P 4 M).index := by
  let X (b : ℝ) := stripJetOperator b P 4 M
  let E (b : ℝ) := X 0 - b • stripWeightCorrection 0 1 P 4
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  have hGauge (b : ℝ) :
      (E b).comp (stripWeightGauge b 0 P 4).toContinuousLinearMap =
        (stripWeightTargetGauge (V := Fibre) b 4).toContinuousLinearMap.comp (X b) := by
    have H := stripJetOperator_weightGauge b 0 P 4 M hM
    rw [sub_zero, retained_weightCorrection_smul P] at H
    exact H
  have hEF (b : ℝ) (hb : b ∈ Icc (0 : ℝ) δ) : (E b).IsFredholm :=
    (ContinuousLinearMap.isFredholm_iff_of_comp_eq (stripWeightGauge b 0 P 4)
      (stripWeightTargetGauge (V := Fibre) b 4) (hGauge b).symm).mp (hFred b hb)
  have hWeight : (X δ).index = (E δ).index := by
    calc
      (X δ).index =
        ((stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (X δ)).index :=
        ((X δ).index_equiv_comp (stripWeightTargetGauge (V := Fibre) δ 4)).symm
      _ = ((E δ).comp (stripWeightGauge δ 0 P 4).toContinuousLinearMap).index :=
        congrArg ContinuousLinearMap.index (hGauge δ).symm
      _ = (E δ).index := (E δ).index_comp_equiv (stripWeightGauge δ 0 P 4)
  refine hWeight.trans ?_
  apply ContinuousLinearMap.index_eq_of_segment (E δ) (X 0)
  intro t
  let b := (1 - (t : ℝ)) * δ
  have hb : b ∈ Icc (0 : ℝ) δ := by
    refine ⟨mul_nonneg (sub_nonneg.mpr t.property.2) hδ, ?_⟩
    simpa only [b, one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 t.property.1) hδ
  have hAffine : (1 - (t : ℝ)) • E δ + (t : ℝ) • X 0 = E b := by
    dsimp only [E, b]
    module
  rw [hAffine]
  exact hEF b hb


include hδ hM hDir in
/-- Both true operators have the same Fredholm index on the exact
retained interval, with the original trace spaces and coefficient. -/
theorem directional_index_eq_growing_of_full_slope_interval
    (a : ℝ) (ha : |a| ≤ δ) :
    (Dir a).index = (stripJetOperator δ P 4 M).index := by
  refine (directional_index_eq_zero_of_full_slope_interval P M hDir a ha).trans ?_
  symm
  apply growing_index_eq_zero_of_retainedFredholm P M hδ hM
  intro b hb
  exact stripGrowing_isFredholm_of_full_slope_interval P M hδ hM hDir hb.1 hb.2

end JainFirst.Native.StripAnalysis

/-- info: 'JainFirst.Native.StripAnalysis.directional_index_eq_growing_of_full_slope_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.directional_index_eq_growing_of_full_slope_interval
