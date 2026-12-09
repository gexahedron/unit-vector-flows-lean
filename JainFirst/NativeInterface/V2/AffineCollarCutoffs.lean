module

public import JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Finset.Lattice.Fold

/-! Smooth cutoffs for the full, pairwise separated affine half-strips. -/

open Complex Function Set TauCeti
open scoped ContDiff BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The complex squared norm is a smooth real-valued polynomial. -/
theorem contDiff_complexNormSq : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
  have h : (fun w : ℂ ↦ reCLM w * reCLM w + imCLM w * imCLM w) = normSq := by
    funext w
    simp only [normSq_apply, reCLM_apply, imCLM_apply]
  rw [← h]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

namespace AffineEndRadii

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- A radius enclosing every doubled input cap, strictly smaller than
the beginning radius of the output half-strip. -/
def outputCutoffRadius : ℝ :=
  Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    fun j ↦ ‖(finiteCoordinate d j : ℂ) - (affineOutputAnchor d hn : ℂ)‖ + 2 * R.input j

theorem inputCap_le_outputCutoffRadius (j : Fin n) :
    ‖(finiteCoordinate d j : ℂ) - (affineOutputAnchor d hn : ℂ)‖ + 2 * R.input j ≤ R.outputCutoffRadius := by
  unfold outputCutoffRadius
  exact Finset.le_sup'
    (fun k : Fin n ↦ ‖(finiteCoordinate d k : ℂ) - (affineOutputAnchor d hn : ℂ)‖ + 2 * R.input k)
    (Finset.mem_univ j)

theorem outputCutoffRadius_lt : R.outputCutoffRadius < R.output :=
  (Finset.sup'_lt_iff _).2 (fun j _ ↦ R.output_wide j)

theorem outputCutoffRadius_pos : 0 < R.outputCutoffRadius :=
  (add_pos_of_nonneg_of_pos (norm_nonneg _) (mul_pos two_pos (R.input_pos ⟨0,hn⟩))).trans_le
    (R.inputCap_le_outputCutoffRadius ⟨0,hn⟩)

private def inputCutoff (j : Fin n) (w : ℂ) : ℝ :=
  Real.smoothTransition ((4 * R.input j ^ 2 - normSq (w - (finiteCoordinate d j : ℂ))) /
    (3 * R.input j ^ 2))

private def outputCutoff (w : ℂ) : ℝ :=
  Real.smoothTransition ((normSq (w - (affineOutputAnchor d hn : ℂ)) - R.outputCutoffRadius ^ 2) /
    (R.output ^ 2 - R.outputCutoffRadius ^ 2))

/-- One smooth cutoff on the common upper half-plane, equal to one on
the full selected end. -/
def collarCutoff (i : Fin (n+1)) : ℂ → ℝ :=
  Fin.cases R.outputCutoff R.inputCutoff i

theorem collarCutoff_nonneg (i : Fin (n+1)) (w : ℂ) : 0 ≤ R.collarCutoff i w := by
  cases i using Fin.cases <;> exact Real.smoothTransition.nonneg _

theorem collarCutoff_le_one (i : Fin (n+1)) (w : ℂ) : R.collarCutoff i w ≤ 1 := by
  cases i using Fin.cases <;> exact Real.smoothTransition.le_one _

theorem collarCutoff_contDiff (i : Fin (n+1)) : ContDiff ℝ ∞ (R.collarCutoff i) := by
  have h (c : ℂ) : ContDiff ℝ ∞ (fun w : ℂ ↦ normSq (w - c)) :=
    contDiff_complexNormSq.comp (contDiff_id.sub contDiff_const)
  cases i using Fin.cases with
  | zero =>
    exact Real.smoothTransition.contDiff.comp (((h _).sub contDiff_const).div_const _)
  | succ j =>
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (h _)).div_const _)

private theorem inputCutoff_one (j : Fin n) {w : ℂ}
    (h : ‖w - (finiteCoordinate d j : ℂ)‖ ≤ R.input j) : R.inputCutoff j w = 1 := by
  have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hDen : 0 < 3 * R.input j ^ 2 := mul_pos (by norm_num) (pow_pos (R.input_pos j) _)
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hDen).2
  rw [one_mul,normSq_eq_norm_sq]
  linarith only [hSq]

private theorem inputCutoff_zero (j : Fin n) {w : ℂ}
    (h : 2 * R.input j ≤ ‖w - (finiteCoordinate d j : ℂ)‖) : R.inputCutoff j w = 0 := by
  have hSq := pow_le_pow_left₀ (mul_nonneg two_pos.le (R.input_pos j).le) h 2
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (mul_nonneg (by norm_num) (sq_nonneg _))
  rw [normSq_eq_norm_sq]
  nlinarith only [hSq]

private theorem outputCutoffDen_pos : 0 < R.output ^ 2 - R.outputCutoffRadius ^ 2 :=
  sub_pos.mpr (pow_lt_pow_left₀ R.outputCutoffRadius_lt R.outputCutoffRadius_pos.le (by decide : (2 : ℕ) ≠ 0))

private theorem outputCutoff_one {w : ℂ}
    (h : R.output ≤ ‖w - (affineOutputAnchor d hn : ℂ)‖) : R.outputCutoff w = 1 := by
  have hr : 0 < R.output := R.radius_pos 0
  have hSq := pow_le_pow_left₀ hr.le h 2
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ R.outputCutoffDen_pos).2
  rw [one_mul,normSq_eq_norm_sq]
  linarith only [hSq]

private theorem outputCutoff_zero {w : ℂ}
    (h : ‖w - (affineOutputAnchor d hn : ℂ)‖ ≤ R.outputCutoffRadius) : R.outputCutoff w = 0 := by
  have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by rw [normSq_eq_norm_sq]; exact sub_nonpos.mpr hSq)
    R.outputCutoffDen_pos.le

theorem collarCutoff_on_chart (i : Fin (n+1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    R.collarCutoff i (outputHalfPlaneCoordinate d ((R.chart i).toFun p)) = 1 := by
  rw [R.chart_apply i hp.2]
  cases i using Fin.cases with
  | zero => exact R.outputCutoff_one (R.output_displacement hp)
  | succ j => exact R.inputCutoff_one j (R.input_displacement j hp)

private theorem outputCutoff_zero_of_input_ne_zero (j : Fin n) {w : ℂ}
    (h : R.inputCutoff j w ≠ 0) : R.outputCutoff w = 0 := by
  have hIn := not_le.mp (fun hi ↦ h (R.inputCutoff_zero j hi))
  have ht := norm_add_le (w - (finiteCoordinate d j : ℂ))
    ((finiteCoordinate d j : ℂ) - (affineOutputAnchor d hn : ℂ))
  rw [sub_add_sub_cancel] at ht
  apply R.outputCutoff_zero
  linarith only [R.inputCap_le_outputCutoffRadius j, hIn, ht]

private theorem inputCutoff_zero_of_input_ne_zero {i j : Fin n} (hij : i ≠ j) {w : ℂ}
    (h : R.inputCutoff i w ≠ 0) : R.inputCutoff j w = 0 := by
  by_contra hj
  have hI := not_le.mp (fun hi ↦ h (R.inputCutoff_zero i hi))
  have hJ := not_le.mp (fun hj' ↦ hj (R.inputCutoff_zero j hj'))
  have ht := norm_add_le ((finiteCoordinate d i : ℂ) - w) (w - (finiteCoordinate d j : ℂ))
  rw [sub_add_sub_cancel, norm_sub_rev (finiteCoordinate d i : ℂ) w] at ht
  linarith only [ht,hI,hJ,R.input_separated i j hij]

/-- The nonzero cutoffs are disjoint in the full upper half-plane coordinate. -/
theorem collarCutoff_other_zero {i j : Fin (n+1)} (hij : i ≠ j) {w : ℂ}
    (h : R.collarCutoff i w ≠ 0) : R.collarCutoff j w = 0 := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      by_contra hj
      exact h (R.outputCutoff_zero_of_input_ne_zero j hj)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact R.outputCutoff_zero_of_input_ne_zero i h
    | succ j => exact R.inputCutoff_zero_of_input_ne_zero (fun he ↦ hij (congrArg Fin.succ he)) h

end AffineEndRadii
end JainFirst.NativeInterface.V2.MarkedAffineSplice
