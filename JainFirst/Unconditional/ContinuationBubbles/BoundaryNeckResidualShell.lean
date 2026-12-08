module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell

/-! Geometry-only bounded-modulus shell comparison, valid on the genuine
closed half-plane using its original within derivatives. -/

@[expose] public noncomputable section

open Complex Function Metric Set
open scoped Real

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem boundary_neck_shell_dist_le_of_scaled_gradient
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {f : ℂ → W}
    {z₀ : ℂ} {a b ξ : ℝ} (hz₀ : z₀.im = 0) (ha : 0 < a) (hb : b ≤ 2*a) (hξ : 0 ≤ ξ)
    (hD : ∀ z ∈ boundaryNeckHalfAnnulus z₀ a b, DifferentiableWithinAt ℝ f boundaryHalfPlane z)
    (hB : ∀ z ∈ boundaryNeckHalfAnnulus z₀ a b,
      ‖z-z₀‖ * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ≤ ξ)
    {x y : ℂ} (hx : x ∈ boundaryNeckHalfAnnulus z₀ a b) (hy : y ∈ boundaryNeckHalfAnnulus z₀ a b) :
    dist (f x) (f y) ≤ (2*(Real.pi+1))*ξ := by
  have h := StripCompactness.halfAnnulus_norm_sub_le_of_weighted_derivative_bound
    (u := f) (K := 2*ξ) (α := a) (β := 0) (γ := (1 : ℝ))
    (by positivity) ha.le le_rfl one_pos ha hz₀
    (fun z hz hlo hhi ↦ hD z ⟨hz,hlo,hhi⟩)
    (fun z hz hlo hhi ↦ by
      have hp : 0 < ‖z-z₀‖ := ha.trans_le hlo
      apply (le_div_iff₀ hp).2
      rw [mul_comm]
      refine (hB z ⟨hz,hlo,hhi⟩).trans ?_
      have hp' : 1/2 ≤ a/‖z-z₀‖ := by
        apply (le_div_iff₀ hp).2
        linarith
      simp only [mul_zero,Real.rpow_one,add_zero]
      nlinarith [mul_nonneg hξ (sub_nonneg.mpr hp')]) hx hy
  rw [dist_eq_norm]
  refine h.trans_eq ?_
  rw [div_self ha.ne',mul_zero,Real.one_rpow,Real.zero_rpow one_ne_zero,add_zero,div_one,mul_one]
  ring

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_neck_shell_dist_le_of_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_neck_shell_dist_le_of_scaled_gradient
