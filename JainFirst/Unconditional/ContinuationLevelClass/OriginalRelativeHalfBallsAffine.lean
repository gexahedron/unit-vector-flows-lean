module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Abel

/-! Real-edge positive affine coordinates preserve the entire closed
relative half-disc, not just its interior or a chosen radial segment. -/

@[expose] public noncomputable section

open Complex Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false

theorem positive_signed_affine_relative_half_balls
    {c : ℂ} (hc : c.im = 0) {d : ℝ} (hd : 0 < d) (z₀ : ℂ) (r : ℝ) :
    let HP := {z : ℂ | 0 ≤ z.im}
    let f (z : ℂ) := c+d • z
    f '' (HP ∩ closedBall z₀ r) = HP ∩ closedBall (f z₀) (d*r) ∧
      f '' (HP ∩ ball z₀ r) = HP ∩ ball (f z₀) (d*r) := by
  let HP := {z : ℂ | 0 ≤ z.im}
  let f (z : ℂ) := c+d • z
  have hDist (z : ℂ) : dist (f z) (f z₀) = d*dist z z₀ := by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖c+d • z-(c+d • z₀)‖ = d*‖z-z₀‖
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  have hHP (z : ℂ) : f z ∈ HP ↔ z ∈ HP := by
    change 0 ≤ (c+d • z).im ↔ 0 ≤ z.im
    rw [add_im,Complex.smul_im,smul_eq_mul,hc,zero_add]
    exact mul_nonneg_iff_of_pos_left hd
  have hSurj (z : ℂ) : f (d⁻¹ • (z-c)) = z := by
    change c+d • (d⁻¹ • (z-c)) = z
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  change f '' (HP ∩ closedBall z₀ r) = HP ∩ closedBall (f z₀) (d*r) ∧
    f '' (HP ∩ ball z₀ r) = HP ∩ ball (f z₀) (d*r)
  constructor
  · ext z
    constructor
    · rintro ⟨x,⟨hx,hxr⟩,rfl⟩
      exact ⟨(hHP x).2 hx,mem_closedBall.2 (by
        rw [hDist]
        exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hxr) hd.le)⟩
    · rintro ⟨hz,hzr⟩
      let x := d⁻¹ • (z-c)
      have he : f x = z := hSurj z
      refine ⟨x,⟨(hHP x).1 (by simpa only [he] using hz),mem_closedBall.2 ?_⟩,he⟩
      have hle : d*dist x z₀ ≤ d*r := by
        rw [← hDist,he]
        exact mem_closedBall.1 hzr
      exact le_of_not_gt fun hh ↦ (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hh hd)
  · ext z
    constructor
    · rintro ⟨x,⟨hx,hxr⟩,rfl⟩
      exact ⟨(hHP x).2 hx,mem_ball.2 (by
        rw [hDist]
        exact mul_lt_mul_of_pos_left (mem_ball.1 hxr) hd)⟩
    · rintro ⟨hz,hzr⟩
      let x := d⁻¹ • (z-c)
      have he : f x = z := hSurj z
      refine ⟨x,⟨(hHP x).1 (by simpa only [he] using hz),mem_ball.2 ?_⟩,he⟩
      have hlt : d*dist x z₀ < d*r := by
        rw [← hDist,he]
        exact mem_ball.1 hzr
      exact lt_of_not_ge fun hh ↦ (not_le_of_gt hlt) (mul_le_mul_of_nonneg_left hh hd.le)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.positive_signed_affine_relative_half_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.positive_signed_affine_relative_half_balls
