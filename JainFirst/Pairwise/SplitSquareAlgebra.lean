module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Squaring the sum of the vertex matrices

A change at one vertex leaves all other entries of the chord tuple fixed.
Computing on the actual finite tuple carrier avoids any choice of a tensor
basis. The diagonal change of evaluation is allowed on the entire matrix.
-/

@[expose] public noncomputable section

open Function
open scoped BigOperators Classical

namespace JainFirst.Pairwise.SplitSquare

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {V A X K : Type} [Field K] (e : X ≃ (V → A))

/-- The factor matrix at one vertex, in the coordinates of the full carrier. -/
def factor (v : V) (M : Matrix A A K) : Matrix X X K := Matrix.of fun y x ↦
  if ∀ w, w ≠ v → e x w = e y w then M (e y v) (e x v) else 0

private def changeAt (x : X) (v : V) (a : A) := e.symm (update (e x) v a)

private theorem factor_apply (v : V) (M : Matrix A A K) (y x : X) :
    factor e v M y x =
      if y = changeAt e x v (e y v) then M (e y v) (e x v) else 0 := by
  have he : (∀ w, w ≠ v → e x w = e y w) ↔ y = changeAt e x v (e y v) := by
    rw [changeAt, ← e.apply_eq_iff_eq, e.apply_symm_apply]
    constructor
    · intro h
      funext w
      by_cases hw : w = v
      · subst w
        rw [update_self]
      · rw [update_of_ne hw, h w hw]
    · intro h w hw
      exact ((congrFun h w).trans (update_of_ne hw _ _)).symm
  simp only [factor, Matrix.of_apply, he]

variable [Fintype A]

private theorem factor_sum (v : V) (M : Matrix A A K) (y x : X) :
    factor e v M y x =
      ∑ a : A, if y = changeAt e x v a then M a (e x v) else 0 := by
  rw [factor_apply, Finset.sum_eq_single (e y v)]
  · intro a _ ha
    apply ite_eq_right
    intro hy
    apply ha
    rw [hy, changeAt, e.apply_symm_apply, update_self]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

variable [Fintype X]

private theorem mul_factor (B : Matrix X X K) (v : V) (M : Matrix A A K) (y x : X) :
    (B * factor e v M) y x =
      ∑ a : A, B y (changeAt e x v a) * M a (e x v) := by
  simp only [Matrix.mul_apply, factor_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

private theorem factor_commute (v w : V) (h : v ≠ w) (M N : Matrix A A K) :
    factor e v M * factor e w N = factor e w N * factor e v M := by
  ext y x
  rw [mul_factor, mul_factor]
  simp only [factor_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [changeAt, e.apply_symm_apply, update_of_ne h, update_of_ne h.symm,
    update_comm h, mul_ite, zero_mul, mul_comm]

private theorem factor_mul (v : V) (M : Matrix A A K) :
    factor e v M * factor e v M = factor e v (M * M) := by
  ext y x
  rw [mul_factor]
  simp only [factor_apply, changeAt, e.apply_symm_apply, update_self, update_idem,
    Matrix.mul_apply]
  by_cases hy : y = e.symm (update (e x) v (e y v))
  · simp only [ite_eq_left hy]
    exact (ite_eq_left hy).symm
  · simp only [ite_eq_right hy, zero_mul, Finset.sum_const_zero]
    exact (ite_eq_right hy).symm

private theorem factor_square (v : V) (M : Matrix A A K) (q : K)
    (h : ∀ y x, (M * M) y x = if y = x then q else 0)
    (y x : X) :
    (factor e v M * factor e v M) y x = if y = x then q else 0 := by
  rw [factor_mul]
  simp only [factor, Matrix.of_apply, h]
  by_cases hy : y = x
  · subst y
    simp
  rw [ite_eq_right hy]
  split
  · rename_i hrest
    apply ite_eq_right
    intro hv
    apply hy
    apply e.injective
    funext w
    by_cases hw : w = v
    · subst w
      exact hv
    exact (hrest w hw).symm
  · rfl

variable [CharP K 2]

private theorem sum_square (M : V → Matrix A A K) (s : Finset V) :
    (∑ v ∈ s, factor e v (M v)) * (∑ v ∈ s, factor e v (M v)) =
      ∑ v ∈ s, factor e v (M v) * factor e v (M v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    let B := factor e v (M v)
    let C := ∑ w ∈ s, factor e w (M w)
    have hc : B * C = C * B := by
      unfold C
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun w hw ↦
        factor_commute e v w (fun h ↦ hv (h.symm ▸ hw)) (M v) (M w)
    have hc' : C * B + C * B = 0 := by
      ext y x
      exact CharTwo.add_self_eq_zero ((C * B) y x)
    rw [Finset.sum_insert hv, Finset.sum_insert hv, ← ih]
    change (B + C) * (B + C) = B * B + C * C
    rw [add_mul, mul_add, mul_add, hc, ← add_assoc, add_assoc (B * B),
      hc', add_zero]

variable [Fintype V]

/-- Mixed vertices cancel in characteristic two. The same endpoint unit is
used for every contribution at a chord, including intermediate chords. -/
theorem square_of_factors (D : Matrix X X K) (M : V → Matrix A A K)
    (q : V → K) (g : X → Kˣ)
    (hM : ∀ v y x, (M v * M v) y x = if y = x then q v else 0)
    (hD : ∀ y x, D y x = (↑(g x / g y) : K) * ∑ v, factor e v (M v) y x) :
    ∀ y x, (D * D) y x = if y = x then ∑ v, q v else 0 := by
  let B : Matrix X X K := ∑ v, factor e v (M v)
  have he (y x : X) : D y x = (↑(g x / g y) : K) * B y x := by
    rw [hD]
    simp only [B, Matrix.sum_apply]
  intro y x
  have hd : (D * D) y x = (↑(g x / g y) : K) * (B * B) y x := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hunit : (↑(g z / g y) : K) * (↑(g x / g z) : K) = ↑(g x / g y) := by
      rw [mul_comm, ← Units.val_mul, div_mul_div_cancel]
    rw [he, he, mul_mul_mul_comm, hunit]
  rw [hd]
  unfold B
  rw [sum_square, Matrix.sum_apply]
  have hs (v : V) := factor_square e v (M v) (q v) (hM v) y x
  simp only [hs]
  by_cases hy : y = x <;> simp [hy]

end JainFirst.Pairwise.SplitSquare
