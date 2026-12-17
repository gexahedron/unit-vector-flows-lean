module

public import JainFirst.Native.StripAnalysis.StripScalarWeightGap
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all JainFirst.Native.BlockF2WeightGauge

/-! A compact perturbation replaces only the norm-conjugated logarithmic
slope by its exact constant plateaus. The underlying derivative and
its moving planes are unchanged. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open NativeInterface.V2 Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "PField" => (Bool → ℝ → Submodule ℝ V)
local notation "Coeff" => Lp (Jet →L[ℝ] V) ∞ ν
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem abs_slopeGap_le (b : ℝ) (hb : 0 ≤ b) (s : ℝ) :
    |scalarStripCrossing b s - stripWeightLogDerivative b s| ≤ 2 * b :=
  (abs_sub _ _).trans (by
    linarith [(show |scalarStripCrossing b s| ≤ b from
      Real.norm_eq_abs _ ▸ norm_scalarStripCrossing_le hb s),
      (abs_stripWeightLogDerivative_le b s).trans_eq (abs_of_nonneg hb)])

private theorem continuous_smoothSlope (b : ℝ) : Continuous (stripWeightLogDerivative b) :=
  continuous_stripWeightLogDerivative b

private theorem memLp_slopeGap (b : ℝ) (hb : 0 ≤ b) :
    MemLp (fun z : Point ↦ (scalarStripCrossing b z.1 - stripWeightLogDerivative b z.1) •
      ContinuousLinearMap.id ℝ V) ∞ ν := by
  have hc : Continuous (fun z : Point ↦
      (scalarStripCrossing b z.1 - stripWeightLogDerivative b z.1) •
        ContinuousLinearMap.id ℝ V) :=
    (((contDiff_scalarStripCrossing b).continuous.sub (continuous_smoothSlope b)).comp
      continuous_fst).smul continuous_const
  apply memLp_top_of_bound hc.aestronglyMeasurable (2 * b)
  exact ae_of_all _ fun z ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))).trans
      (abs_slopeGap_le b hb z.1)

theorem memLp_plateauValueSymbol (b : ℝ) (hb : 0 ≤ b) :
    MemLp (fun z : Point ↦ scalarStripCrossing b z.1 •
      ContinuousLinearMap.fst ℝ V (V × V)) ∞ ν := by
  have hc : Continuous (fun z : Point ↦ scalarStripCrossing b z.1 •
      ContinuousLinearMap.fst ℝ V (V × V)) :=
    ((contDiff_scalarStripCrossing b).continuous.comp continuous_fst).smul continuous_const
  apply memLp_top_of_bound hc.aestronglyMeasurable b
  exact ae_of_all _ fun z ↦ by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans
      (norm_scalarStripCrossing_le hb z.1)

/-- The literal original physical jet, subtracting only the smooth
plateau approximation to the logarithmic gauge slope on its value slot. -/
def stripPlateauWeightSymbol (M : Coeff) (b : ℝ) (hb : 0 ≤ b) : Coeff :=
  M - (memLp_plateauValueSymbol b hb).toLp _

theorem stripPlateauWeightSymbol_ae (M : Coeff) (b : ℝ) (hb : 0 ≤ b) :
    ∀ᵐ z ∂ν, ∀ j : Jet, stripPlateauWeightSymbol M b hb z j =
      M z j - scalarStripCrossing b z.1 • j.1 := by
  let f (z : Point) := scalarStripCrossing b z.1 • ContinuousLinearMap.fst ℝ V (V × V)
  let hf : MemLp f ∞ ν := memLp_plateauValueSymbol b hb
  filter_upwards [Lp.coeFn_sub M (hf.toLp f), hf.coeFn_toLp] with z hz hF j
  have hh : stripPlateauWeightSymbol M b hb z = M z - f z := by
    change (M - hf.toLp f) z = _
    rw [hz, Pi.sub_apply, hF]
  rw [hh]
  rfl

variable [FiniteDimensional ℝ V] [CompleteSpace V]

theorem isCompactOperator_smoothWeightSymbol_sub_plateau
    (P : PField) (M : Coeff) (b : ℝ) (hb : 0 ≤ b) :
    IsCompactOperator (stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol M b) -
      stripJetOperator 0 P 4 (stripPlateauWeightSymbol M b hb)) := by
  let A := stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol M b)
  let B := stripJetOperator 0 P 4 (stripPlateauWeightSymbol M b hb)
  let f (z : Point) := (scalarStripCrossing b z.1 - stripWeightLogDerivative b z.1) •
    ContinuousLinearMap.id ℝ V
  let hf : MemLp f ∞ ν := memLp_slopeGap b hb
  let C := hf.toLp f
  let E := (Lp.operatorMultiplication 4 C).comp (stripGrowingValueL 0 P 4)
  have he : A - B = E := by
    ext1 x
    apply Lp.ext
    change A x - B x =ᵐ[ν] E x
    filter_upwards [Lp.coeFn_sub (A x) (B x),
      stripJetOperator_ae 0 P 4 (stripSmoothWeightSpliceSymbol M b) x,
      stripJetOperator_ae 0 P 4 (stripPlateauWeightSymbol M b hb) x,
      stripSmoothWeightSpliceSymbol_ae M b, stripPlateauWeightSymbol_ae M b hb,
      Lp.operatorMultiplication_ae C (stripGrowingValueL 0 P 4 x),
      hf.coeFn_toLp, stripGrowingValueL_ae 0 P 4 x] with z hz ha hB hm hn hE hC hv
    change A x z = _ at ha
    change B x z = _ at hB
    change E x z = _ at hE
    change C z = f z at hC
    rw [hz, Pi.sub_apply, ha, hB, hE, hC, hv, hm, hn]
    rw [show f z (x.val z).1 =
      (scalarStripCrossing b z.1 - stripWeightLogDerivative b z.1) • (x.val z).1 from rfl,
      sub_smul]
    abel
  change IsCompactOperator (A - B)
  rw [he]
  have hStep : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (show Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  apply isCompactOperator_stripGrowingValue_mul_of_vanishing 0 le_rfl P
    (p := (4 : ℝ≥0)) (by norm_num) C (fun n ↦ (2 * b) / ((n : ℝ) + 1))
    (fun _ ↦ by positivity) (hStep.const_div_atTop (2 * b))
  intro n
  filter_upwards [hf.coeFn_toLp] with z hz ht
  change C z = f z at hz
  rw [hz]
  change ‖(scalarStripCrossing b z.1 - stripWeightLogDerivative b z.1) •
    ContinuousLinearMap.id ℝ V‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))).trans ?_
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero, zero_add, div_one] using abs_slopeGap_le b hb z.1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : 1 < |z.1| := hn'.trans_lt ht
  have hRead : scalarStripCrossing b z.1 = if 0 ≤ z.1 then b else -b := by
    by_cases h : 0 ≤ z.1
    · rw [ite_eq_left h]
      exact scalarStripCrossing_right b (by simpa only [abs_of_nonneg h] using hs.le)
    · rw [ite_eq_right h]
      apply scalarStripCrossing_left b
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      linarith
  rw [abs_sub_comm, hRead]
  have hm := abs_stripWeightLogDerivative_sub_directional_le hb (abs_pos.mp (zero_lt_one.trans hs))
  refine hm.trans ?_
  apply (div_le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans hs)) (by positivity)).mpr
  have h₁ : (n : ℝ) + 1 ≤ 2 * |z.1| := by linarith
  have h₂ : 2 * |z.1| ≤ 2 * |z.1| ^ 2 := by nlinarith
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left (h₁.trans h₂) hb

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
