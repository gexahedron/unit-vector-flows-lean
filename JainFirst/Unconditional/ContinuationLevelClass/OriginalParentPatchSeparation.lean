module

public import JainFirst.StableExtraction3PlaneRescaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A descendant replacement supported at a genuine shrinking parent
radius cannot change the pre-existing original parent reads off its
actual attachment. This proof is topological (no new PDE after cutting). -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem actual_affine_child_patch_separated_from_fixed_parent_test
    {c a : ℕ → ℂ} {r b : ℕ → ℝ} {q : ℂ} {A : Set ℂ}
    (hA : IsCompact A) (hq : q ∉ A)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (hAt : Tendsto (fun n ↦ (a n-c n)/(r n:ℂ)) atTop (𝓝 q))
    (hWidth : Tendsto (fun n ↦ b n/|r n|) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ z ∈ A, b n < dist (StableExtraction.planeRescale (c n) (r n) z) (a n) := by
  obtain ⟨ε,hε,hAε⟩ := Metric.mem_nhds_iff.1 (hA.isClosed.isOpen_compl.mem_nhds (show q ∈ Aᶜ from hq))
  filter_upwards [hr,hAt.eventually (ball_mem_nhds _ (show 0 < ε/3 by positivity)),
    hWidth.eventually (Iio_mem_nhds (show 0 < ε/3 by positivity))] with n hn hC hB z hz
  let w := (a n-c n)/(r n:ℂ)
  have hC' : dist w q < ε/3 := hC
  have hZ : ε ≤ dist z q := le_of_not_gt (fun h ↦ (hAε (mem_ball.2 h)) hz)
  have hSep : ε/3 < dist z w := by linarith only [dist_triangle z w q,hC',hZ,hε]
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hPhys : dist (StableExtraction.planeRescale (c n) (r n) z) (a n) = |r n| * dist z w := by
    have hW : (r n:ℂ)*w = a n-c n := by dsimp only [w]; field_simp [hr']
    rw [dist_eq_norm,dist_eq_norm,StableExtraction.planeRescale,Complex.real_smul,
      show c n+(r n:ℂ)*z-a n = (r n:ℂ)*(z-w) by rw [mul_sub,hW]; abel,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [hPhys]
  calc
    b n < (ε/3) * |r n| := (div_lt_iff₀ (abs_pos.2 hn)).1 hB
    _ = |r n| * (ε/3) := mul_comm _ _
    _ < |r n| * dist z w := mul_lt_mul_of_pos_left hSep (abs_pos.2 hn)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.actual_affine_child_patch_separated_from_fixed_parent_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.actual_affine_child_patch_separated_from_fixed_parent_test
