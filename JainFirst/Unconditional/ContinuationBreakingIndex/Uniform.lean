module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# One later neck for the retained corrections

The original correction family has a common exponential bound in its own
completed source norms.  This lemma chooses one later neck at which all of
those same corrections lie in a prescribed source ball and satisfy the
quantitative smallness required by the one-phase inverse.  Source spaces may
depend on both the breaking and the neck.  No correction is reselected.
-/

@[expose] public noncomputable section

open Filter Metric Set Topology

namespace JainFirst.Unconditional.ContinuationBreakingIndex

set_option autoImplicit false

/-- A common exponential estimate gives a single tail on which the literal
retained states are in the remainder ball and their derivative perturbation
is small enough for a uniformly bounded sliced inverse.  The family need
not be finite once its constants have already been chosen uniformly. -/
theorem exists_uniform_small_neck
    {ι : Type*} {X : ι → ℝ → Type*}
    [∀ i R, NormedAddCommGroup (X i R)]
    (x : ∀ i R, X i R) (start κ C₀ ρ q : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hq : 0 ≤ q)
    (hBound : ∀ i R, start ≤ R → ‖x i R‖ ≤ C₀ * Real.exp (-κ * R)) :
    ∃ N : ℝ, start ≤ N ∧ ∀ i R, N ≤ R →
      ‖x i R‖ < ρ ∧ q * ‖x i R‖ < 1 := by
  have hDecay : Tendsto (fun R : ℝ ↦ C₀ * Real.exp (-κ * R)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul C₀
  have hSmall : ∀ᶠ R : ℝ in atTop, C₀ * Real.exp (-κ * R) < ρ :=
    (tendsto_order.1 hDecay).2 ρ hρ
  have hProduct : Tendsto (fun R : ℝ ↦ q * (C₀ * Real.exp (-κ * R))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul q
  have hInverse : ∀ᶠ R : ℝ in atTop, q * (C₀ * Real.exp (-κ * R)) < 1 :=
    (tendsto_order.1 hProduct).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hSmall.and hInverse)
  refine ⟨max start N, le_max_left _ _, fun i R hR ↦ ?_⟩
  have hStart : start ≤ R := (le_max_left _ _).trans hR
  have hTail : N ≤ R := (le_max_right _ _).trans hR
  exact ⟨(hBound i R hStart).trans_lt (hN R hTail).1,
    (mul_le_mul_of_nonneg_left (hBound i R hStart) hq).trans_lt (hN R hTail).2⟩

end JainFirst.Unconditional.ContinuationBreakingIndex
