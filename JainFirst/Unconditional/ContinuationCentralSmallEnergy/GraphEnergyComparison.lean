module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphAlgebra
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Pointwise graph area is controlled by the original energy plus a
bounded base contribution. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bound graph density after the inverse gauge by a multiple of one plus
the original longitudinal energy. -/
theorem graph_density_le_native_add_one
    (g : ((ℝ × ℝ) × V) →L[ℝ] ((ℝ × ℝ) × V))
    (J : ((ℝ × ℝ) × V) →L[ℝ] ((ℝ × ℝ) × V))
    (A : ((ℝ × ℝ) × V) →L[ℝ] ((ℝ × ℝ) × V) →L[ℝ] ℝ)
    (v : V) {e μ : ℝ} (hμ : 0 < μ) (he : μ * ‖v‖ ^ 2 ≤ e) :
    A (g ((1,0),v)) (J (g ((1,0),v))) ≤
      (‖A‖ * ‖J‖ * ‖g‖ ^ 2 * max 1 (1 / μ)) * (1 + e) := by
  let q : (ℝ × ℝ) × V := ((1,0),v)
  let w := g q
  have h₁ := (le_abs_self (A w (J w))).trans ((A w).le_opNorm (J w))
  have h₂ := mul_le_mul (A.le_opNorm w) (J.le_opNorm w) (norm_nonneg _) (by positivity)
  have h₃ : A w (J w) ≤ ‖A‖ * ‖J‖ * ‖w‖ ^ 2 := by
    refine h₁.trans (h₂.trans_eq ?_)
    ring
  have hw : ‖w‖ ^ 2 ≤ ‖g‖ ^ 2 * ‖q‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (g.le_opNorm q) _
  have hv : ‖v‖ ^ 2 ≤ (1 / μ) * e := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hμ, mul_comm]
    exact he
  have hq : ‖q‖ ^ 2 ≤ max 1 (1 / μ) * (1 + e) := by
    have hnorm : ‖q‖ = max 1 ‖v‖ := by
      change max ‖((1,0) : ℝ × ℝ)‖ ‖v‖ = max 1 ‖v‖
      norm_num [Prod.norm_def]
    have he0 : 0 ≤ e := (by positivity : 0 ≤ μ * ‖v‖ ^ 2).trans he
    have h1 : 1 ≤ max 1 (1 / μ) := le_max_left _ _
    have h2 : 1 / μ ≤ max 1 (1 / μ) := le_max_right _ _
    rw [hnorm]
    rcases le_total 1 ‖v‖ with h | h
    · rw [max_eq_right h]
      exact hv.trans ((mul_le_mul_of_nonneg_right h2 he0).trans (by nlinarith))
    · rw [max_eq_left h, one_pow]
      nlinarith
  calc
    A w (J w) ≤ ‖A‖ * ‖J‖ * ‖w‖ ^ 2 := h₃
    _ ≤ ‖A‖ * ‖J‖ * (‖g‖ ^ 2 * (max 1 (1 / μ) * (1 + e))) :=
      mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hq (by positivity)))
        (by positivity)
    _ = _ := by ring

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.graph_density_le_native_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.graph_density_le_native_add_one
