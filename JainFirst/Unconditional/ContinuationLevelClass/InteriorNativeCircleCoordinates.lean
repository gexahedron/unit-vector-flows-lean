module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The actual positive disc cut and its circumscribed physical
rectangle use these two inverse affine reads. The inequalities are
the complete fit of the two regions, not an orientation shorthand. -/

@[expose] public noncomputable section

open Complex Set
namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 980000

def nativeCircleRead (x y r : ℝ) : C(ℝ × ℝ,ℂ) :=
  ⟨fun z ↦ ↑((z.1-x)/r) + ↑((z.2-y)/r)*Complex.I,by fun_prop⟩

def nativeCircleWrite (x y r : ℝ) : C(ℂ,ℝ × ℝ) :=
  ⟨fun z ↦ (x+r*z.re,y+r*z.im),by fun_prop⟩

theorem nativeCircleRead_re (x y r : ℝ) (z : ℝ × ℝ) :
    (nativeCircleRead x y r z).re = (z.1-x)/r := by
  simp [nativeCircleRead,Complex.mul_re]

theorem nativeCircleRead_im (x y r : ℝ) (z : ℝ × ℝ) :
    (nativeCircleRead x y r z).im = (z.2-y)/r := by
  simp [nativeCircleRead,Complex.mul_im]

theorem nativeCircleWrite_read (x y r : ℝ) (hr : r ≠ 0) (z : ℝ × ℝ) :
    nativeCircleWrite x y r (nativeCircleRead x y r z) = z := by
  apply Prod.ext
  · change x+r*(nativeCircleRead x y r z).re = z.1
    rw [nativeCircleRead_re,← mul_div_assoc,mul_div_cancel_left₀ _ hr]
    ring
  · change y+r*(nativeCircleRead x y r z).im = z.2
    rw [nativeCircleRead_im,← mul_div_assoc,mul_div_cancel_left₀ _ hr]
    ring

theorem nativeCircleRead_write (x y r : ℝ) (hr : r ≠ 0) (z : ℂ) :
    nativeCircleRead x y r (nativeCircleWrite x y r z) = z := by
  have h₁ : (x+r*z.re-x)/r = z.re := by
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hr]
  have h₂ : (y+r*z.im-y)/r = z.im := by
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hr]
  change ↑((x+r*z.re-x)/r) + ↑((y+r*z.im-y)/r)*Complex.I = z
  rw [h₁,h₂]
  exact Complex.re_add_im z

theorem nativeCircleRead_norm_one_le_of_outside_square
    {x y r : ℝ} (hr : 0 < r) (z : ℝ × ℝ)
    (hz : z.1 ≤ x-r ∨ x+r ≤ z.1 ∨ z.2 ≤ y-r ∨ y+r ≤ z.2) :
    1 ≤ ‖nativeCircleRead x y r z‖ := by
  let R := nativeCircleRead x y r
  have h₁ : (R z).re = (z.1-x)/r := nativeCircleRead_re x y r z
  have h₂ : (R z).im = (z.2-y)/r := nativeCircleRead_im x y r z
  rcases hz with hz|hz|hz|hz
  · have h : (R z).re ≤ -1 := by rw [h₁]; exact (div_le_iff₀ hr).2 (by linarith)
    exact (by linarith : 1 ≤ -(R z).re).trans
      ((neg_le_abs (R z).re).trans (Complex.abs_re_le_norm _))
  · have h : 1 ≤ (R z).re := by rw [h₁]; exact (le_div_iff₀ hr).2 (by linarith)
    exact h.trans ((le_abs_self (R z).re).trans (Complex.abs_re_le_norm _))
  · have h : (R z).im ≤ -1 := by rw [h₂]; exact (div_le_iff₀ hr).2 (by linarith)
    exact (by linarith : 1 ≤ -(R z).im).trans
      ((neg_le_abs (R z).im).trans (Complex.abs_im_le_norm _))
  · have h : 1 ≤ (R z).im := by rw [h₂]; exact (le_div_iff₀ hr).2 (by linarith)
    exact h.trans ((le_abs_self (R z).im).trans (Complex.abs_im_le_norm _))

theorem nativeCircleRead_norm_le_two_on_square
    {x y r : ℝ} (hr : 0 < r) (z : ℝ × ℝ)
    (hz : z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r)) :
    ‖nativeCircleRead x y r z‖ ≤ 2 := by
  let R := nativeCircleRead x y r
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₁ : |(R z).re| ≤ 1 := by
    rw [abs_le,show (R z).re = (z.1-x)/r from nativeCircleRead_re x y r z]
    exact ⟨(le_div_iff₀ hr).2 (by linarith [hz.1.1]),(div_le_iff₀ hr).2 (by linarith [hz.1.2])⟩
  have h₂ : |(R z).im| ≤ 1 := by
    rw [abs_le,show (R z).im = (z.2-y)/r from nativeCircleRead_im x y r z]
    exact ⟨(le_div_iff₀ hr).2 (by linarith [hz.2.1]),(div_le_iff₀ hr).2 (by linarith [hz.2.2])⟩
  linarith

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.nativeCircleWrite_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.nativeCircleWrite_read

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.nativeCircleRead_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.nativeCircleRead_write

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.nativeCircleRead_norm_one_le_of_outside_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.nativeCircleRead_norm_one_le_of_outside_square

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.nativeCircleRead_norm_le_two_on_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.nativeCircleRead_norm_le_two_on_square
