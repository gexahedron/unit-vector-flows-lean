module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Tactic.Linarith

/-!
# Actual derivative control from the quadratic remainder

The two-point quadratic estimate already used by the original Newton
construction controls the derivative at every interior state.  The bound
is obtained by shrinking a neighbourhood of that state; no compactness of
the infinite-dimensional source ball or separate derivative estimate is
assumed.
-/

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBreakingIndex

set_option autoImplicit false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivative defect at an interior state is bounded by the
original quadratic remainder constant times twice the state norm. -/
theorem norm_derivative_sub_le_of_quadratic_remainder
    (f : X → Y) (L A : X →L[ℝ] Y) {C ρ : ℝ} (hC : 0 ≤ C)
    (hQuadratic : ∀ u ∈ closedBall (0 : X) ρ, ∀ v ∈ closedBall (0 : X) ρ,
      ‖(f u - f 0 - L u) - (f v - f 0 - L v)‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    {x : X} (hx : ‖x‖ < ρ) (hf : HasFDerivAt f A x) :
    ‖A - L‖ ≤ 2 * C * ‖x‖ := by
  have hR : HasFDerivAt (fun u : X ↦ f u - f 0 - L u) (A - L) x :=
    (hf.sub_const (f 0)).sub L.hasFDerivAt
  have hxBall : x ∈ closedBall (0 : X) ρ := mem_closedBall_zero_iff.mpr hx.le
  have hBall : ∀ᶠ u in 𝓝 x, u ∈ closedBall (0 : X) ρ :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)) ball_subset_closedBall
  apply le_of_forall_pos_le_add
  intro η hη
  have hDen : 0 < C + 1 := by linarith
  have hTol : 0 < η / (C + 1) := div_pos hη hDen
  have hCTol : C * (η / (C + 1)) ≤ η := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).mpr
    nlinarith
  have hNorm : ∀ᶠ u in 𝓝 x, ‖u‖ < ‖x‖ + η / (C + 1) :=
    continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_of_pos_right ‖x‖ hTol))
  apply hR.le_of_lip' (by positivity)
  filter_upwards [hBall, hNorm] with u hu hnu
  have hCoef : C * (‖u‖ + ‖x‖) ≤ 2 * C * ‖x‖ + η := by
    have hMul := mul_le_mul_of_nonneg_left hnu.le hC
    nlinarith
  exact (hQuadratic u hu x hxBall).trans
    (mul_le_mul_of_nonneg_right hCoef (norm_nonneg (u - x)))

/-- The derivative supplied by Lean at the same state obeys the same
bound; the equation and its original centre linearization are retained. -/
theorem norm_fderiv_sub_le_of_quadratic_remainder
    (f : X → Y) (L : X →L[ℝ] Y) {C ρ : ℝ} (hC : 0 ≤ C)
    (hQuadratic : ∀ u ∈ closedBall (0 : X) ρ, ∀ v ∈ closedBall (0 : X) ρ,
      ‖(f u - f 0 - L u) - (f v - f 0 - L v)‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    {x : X} (hx : ‖x‖ < ρ) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x - L‖ ≤ 2 * C * ‖x‖ :=
  norm_derivative_sub_le_of_quadratic_remainder f L (fderiv ℝ f x)
    hC hQuadratic hx hf.hasFDerivAt

end JainFirst.Unconditional.ContinuationBreakingIndex
