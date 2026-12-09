module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Algebra.Order.Field.Basic

/-! A centered source window retains its sign and inverse coordinates:
the two original real tests fit in the physical rectangle, and the
same nonzero positive cut radius reads them back exactly. -/

@[expose] public noncomputable section

open Set

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

theorem native_axisCoord_bounds {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    2*u-1 ∈ Icc (-1:ℝ) 1 := by
  have h₂ : 0 ≤ (2:ℝ) := le_trans zero_le_one one_le_two
  refine ⟨?_,?_⟩
  · have h := sub_le_sub_right (mul_le_mul_of_nonneg_left hu.1 h₂) 1
    simpa only [mul_zero,zero_sub] using h
  · have h := sub_le_sub_right (mul_le_mul_of_nonneg_left hu.2 h₂) 1
    have hOne : (2:ℝ)*1-1 = 1 := by rw [mul_one,← one_add_one_eq_two,add_sub_cancel_right]
    exact h.trans_eq hOne

theorem centered_real_radius_read {x y r s t : ℝ} (hr : 0 < r)
    (hs : s ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    (x+r*s,y+r*t) ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r) ∧
      (x+r*s-x)/r = s ∧ (y+r*t-y)/r = t := by
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_⟩
  · simpa only [mul_neg,mul_one,← sub_eq_add_neg] using
      add_le_add_right (mul_le_mul_of_nonneg_left hs.1 hr.le) x
  · simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hr.le) x
  · simpa only [mul_neg,mul_one,← sub_eq_add_neg] using
      add_le_add_right (mul_le_mul_of_nonneg_left ht.1 hr.le) y
  · simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hr.le) y
  · rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hr.ne']
  · rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hr.ne']

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.centered_real_radius_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.centered_real_radius_read

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_axisCoord_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_axisCoord_bounds
