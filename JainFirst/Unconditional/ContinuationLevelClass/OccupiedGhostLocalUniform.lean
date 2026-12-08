module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An occupied lens's existing pointwise ghost mark upgrades to
locally uniform convergence once the same mean-value estimates are
retained on fixed source balls. This supplies complete compact annuli
avoiding the old sites rather than individual sampled rays. -/

@[expose] public noncomputable section

open Complex Filter Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false

theorem native_ghost_locally_uniform_of_fixed_ball_estimates
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set ℂ} {f : ℕ → ℂ → W} {q : W}
    (hVal : ∀ x ∈ S, Tendsto (fun n ↦ f n x) atTop (𝓝 q))
    (hBall : ∀ x ∈ S, ∃ r > 0,
      (∀ᶠ n in atTop, ∀ y ∈ closedBall x r, DifferentiableAt ℝ (f n) y) ∧
      ∀ η > 0, ∀ᶠ n in atTop, ∀ y ∈ closedBall x r, ‖fderiv ℝ (f n) y‖ ≤ η) :
    TendstoLocallyUniformlyOn f (fun _ ↦ q) atTop S := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε x hx
  obtain ⟨r,hr,hDif,hBound⟩ := hBall x hx
  refine ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),?_⟩
  have hPos : 0 < ε/(2*r) := by positivity
  filter_upwards [hDif,hBound (ε/(2*r)) hPos,
    (hVal x hx).eventually (ball_mem_nhds q (half_pos hε))] with n hDn hBn hP y hy
  have hyR : ‖y-x‖ ≤ r := by simpa only [dist_eq_norm] using (mem_ball.1 hy).le
  have hd := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    hDn hBn (mem_closedBall_self hr.le) (ball_subset_closedBall hy)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hyR hPos.le)
  rw [show ε/(2*r)*r = ε/2 by field_simp [hr.ne']] at hd'
  have hDy : dist (f n y) (f n x) ≤ ε/2 := by simpa only [dist_eq_norm] using hd'
  calc
    dist q (f n y) ≤ dist q (f n x)+dist (f n x) (f n y) := dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add_of_lt_of_le (by rw [dist_comm]; exact mem_ball.1 hP)
      (by rw [dist_comm]; exact hDy)
    _ = ε := add_halves ε

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_ghost_locally_uniform_of_fixed_ball_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_ghost_locally_uniform_of_fixed_ball_estimates
