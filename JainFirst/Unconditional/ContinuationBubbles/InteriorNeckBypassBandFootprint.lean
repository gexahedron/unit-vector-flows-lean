module

public import JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation
import all JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation

/-! An already represented signed chart that shrinks to a nonzero
point of an intermediate positive lens has a true radial envelope at
the lens scale. This uses its original physical affine footprint. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A genuine nonzero intrusive point pays only inside fixed positive
radial bounds of its lens. This is uniform over the original affine
footprint of any fixed bounded old trim. -/
theorem native_old_intrusive_footprint_radial_envelope
    {a c : ℕ → ℂ} {d r : ℕ → ℝ} {q : ℂ} (hq : q ≠ 0) (hd : ∀ n, 0 < d n)
    {T : Set ℂ} (hT : Bornology.IsBounded T)
    (hCentre : Tendsto (fun n ↦ (a n-c n)/(d n : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ r n/d n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ z ∈ affineFootprint (a n) (r n) T,
      (‖q‖/2)*d n ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ (2*‖q‖)*d n := by
  have hqN : 0 < ‖q‖ := norm_pos_iff.mpr hq
  filter_upwards [affineFootprint_child_subset_eventually hT hCentre hScale (half_pos hqN)]
    with n hn z hz
  rw [affineFootprint_nested_readback (a := c n) (hd n).ne'] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  have hxNear : ‖x-q‖ < ‖q‖/2 := by simpa only [mem_ball,dist_eq_norm] using hn hx
  have hxMin : ‖q‖ ≤ ‖x-q‖+‖x‖ := by
    have h := norm_add_le (q-x) x
    rwa [sub_add_cancel,norm_sub_rev q x] at h
  have hxMax : ‖x‖ ≤ ‖x-q‖+‖q‖ := by
    have h := norm_add_le (x-q) q
    rwa [sub_add_cancel] at h
  change (‖q‖/2)*d n ≤ ‖c n+(d n : ℂ)*x-c n‖ ∧
    ‖c n+(d n : ℂ)*x-c n‖ ≤ (2*‖q‖)*d n
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd n)]
  simpa only [mul_comm (d n)] using And.intro
    (mul_le_mul_of_nonneg_right (by linarith : ‖q‖/2 ≤ ‖x‖) (hd n).le)
    (mul_le_mul_of_nonneg_right (by linarith : ‖x‖ ≤ 2*‖q‖) (hd n).le)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_old_intrusive_footprint_radial_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_old_intrusive_footprint_radial_envelope
