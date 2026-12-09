module

public import JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two actual bounded child footprints near different finite
coordinates on the same signed parent chart are physically disjoint,
even when both normalized widths go to zero. -/

@[expose] public section

open Complex Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem actual_child_test_in_parent_ball
    {a c : ℕ → ℂ} {r s : ℕ → ℝ} {q : ℂ} {B : Set ℂ}
    (hB : Bornology.IsBounded B) (hR : ∀ᶠ n in atTop, r n ≠ 0)
    (hAt : Tendsto (fun n ↦ (c n-a n)/(r n:ℂ)) atTop (𝓝 q))
    (hSmall : Tendsto (fun n ↦ s n/r n) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, affineFootprint (c n) (s n) B ⊆
      affineFootprint (a n) (r n) (ball q δ) := by
  filter_upwards [hR,affineFootprint_child_subset_eventually hB hAt hSmall hδ] with n hn hsub
  rw [affineFootprint_nested_readback hn B]
  exact image_mono hsub

/-- The same signed parent affine source separates both children. -/
theorem actual_smaller_sibling_tests_eventually_disjoint
    {a c c' : ℕ → ℂ} {r s s' : ℕ → ℝ} {q q' : ℂ} {A B : Set ℂ}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hR : ∀ᶠ n in atTop, r n ≠ 0) (hq : q ≠ q')
    (hAt : Tendsto (fun n ↦ (c n-a n)/(r n:ℂ)) atTop (𝓝 q))
    (hSmall : Tendsto (fun n ↦ s n/r n) atTop (𝓝 0))
    (hAt' : Tendsto (fun n ↦ (c' n-a n)/(r n:ℂ)) atTop (𝓝 q'))
    (hSmall' : Tendsto (fun n ↦ s' n/r n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Disjoint (affineFootprint (c n) (s n) A) (affineFootprint (c' n) (s' n) B) := by
  let δ := dist q q'/3
  have hδ : 0 < δ := div_pos (dist_pos.2 hq) (by norm_num)
  have hBalls : Disjoint (ball q δ) (ball q' δ) := by
    apply Metric.ball_disjoint_ball
    dsimp [δ]
    linarith [dist_nonneg (x := q) (y := q')]
  filter_upwards [hR,actual_child_test_in_parent_ball hA hR hAt hSmall hδ,
    actual_child_test_in_parent_ball hB hR hAt' hSmall' hδ] with n hn hc hk
  have hrC : (r n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hInj : Injective (fun z : ℂ ↦ a n + (r n : ℂ)*z) := by
    intro z w hz
    exact mul_left_cancel₀ hrC (add_left_cancel hz)
  exact (Set.disjoint_image_of_injective hInj hBalls).mono hc hk

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.actual_child_test_in_parent_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.actual_child_test_in_parent_ball

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.actual_smaller_sibling_tests_eventually_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.actual_smaller_sibling_tests_eventually_disjoint
