module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# One surviving class in each factor gives one in a split product

For finite factor generator sets `C v` and factor count matrices `d v`, the split product
coefficient `splitCoeff d x y = Σ v, d v (x v) (y v) · [x w = y w for all w ≠ v]` is the
coefficient table of the literal split self differential (one active factor, the others
stationary). If each factor has a vector `c v` killed by `d v` from the left and a vector `l v`
killed by `d v` from the right with `⟪c v, l v⟫ = 1`, the products `Π c v` and `Π l v` have the
same three properties for `splitCoeff d`. No factor `d v ∘ d v = 0` and no Künneth theorem is
used. This is pure finite algebra.
-/

@[expose] public section

open scoped BigOperators

namespace JainFirst.Unconditional.PSS

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ v, Fintype (C v)]
  [∀ v, DecidableEq (C v)] {k : Type} [Field k]

/-- The split product coefficient: exactly one factor moves. -/
def splitCoeff (d : ∀ v, C v → C v → k) (x y : ∀ v, C v) : k :=
  ∑ v, d v (x v) (y v) * if ∀ w, w ≠ v → x w = y w then 1 else 0

/-- Summing over the tuples that agree with `z` away from `v` is summing over `C v`. -/
theorem sum_agree_away (z : ∀ v, C v) (v : ι) (F : (∀ w, C w) → k) :
    ∑ x : ∀ w, C w, F x * (if ∀ w, w ≠ v → x w = z w then 1 else 0) =
      ∑ a : C v, F (Function.update z v a) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun x : ∀ w, C w ↦ ∀ w, w ≠ v → x w = z w) =
      Finset.univ.image (fun a : C v ↦ Function.update z v a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨x v, ?_⟩
      funext w
      by_cases hw : w = v
      · subst hw
        simp
      · rw [Function.update_of_ne hw]
        exact (hx w hw).symm
    · rintro ⟨a, rfl⟩ w hw
      exact Function.update_of_ne hw a z
  rw [himg, Finset.sum_image]
  intro a _ b _ hab
  simpa using congrFun hab v

/-- The same, with the agreement written `z w = x w`. -/
theorem sum_agree_away' (z : ∀ v, C v) (v : ι) (F : (∀ w, C w) → k) :
    ∑ x : ∀ w, C w, F x * (if ∀ w, w ≠ v → z w = x w then 1 else 0) =
      ∑ a : C v, F (Function.update z v a) := by
  rw [← sum_agree_away z v F]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  exact if_congr ⟨fun h w hw ↦ (h w hw).symm, fun h w hw ↦ (h w hw).symm⟩ rfl rfl

omit [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)] in
/-- A product over an updated tuple splits off the updated factor. -/
theorem prod_update (c : ∀ v, C v → k) (z : ∀ v, C v) (v : ι) (a : C v) :
    ∏ w, c w (Function.update z v a w) = c v a * ∏ w ∈ Finset.univ.erase v, c w (z w) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun w hw ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

/-- Left annihilation passes to the split product. -/
theorem sum_prod_mul_splitCoeff (d : ∀ v, C v → C v → k) (c : ∀ v, C v → k)
    (hc : ∀ v b, ∑ a, c v a * d v a b = 0) (z : ∀ v, C v) :
    ∑ x : ∀ v, C v, (∏ w, c w (x w)) * splitCoeff d x z = 0 := by
  simp only [splitCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [sum_agree_away z v (fun x ↦ (∏ w, c w (x w)) * d v (x v) (z v))]
  simp_rw [prod_update, Function.update_self]
  calc ∑ a, c v a * (∏ w ∈ Finset.univ.erase v, c w (z w)) * d v a (z v)
      = (∏ w ∈ Finset.univ.erase v, c w (z w)) * ∑ a, c v a * d v a (z v) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = 0 := by rw [hc, mul_zero]

/-- Right annihilation passes to the split product. -/
theorem sum_splitCoeff_mul_prod (d : ∀ v, C v → C v → k) (l : ∀ v, C v → k)
    (hl : ∀ v a, ∑ b, d v a b * l v b = 0) (x : ∀ v, C v) :
    ∑ y : ∀ v, C v, splitCoeff d x y * ∏ w, l w (y w) = 0 := by
  simp only [splitCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hre : ∀ y : ∀ w, C w, d v (x v) (y v) * (if ∀ w, w ≠ v → x w = y w then 1 else 0) *
      ∏ w, l w (y w) = (d v (x v) (y v) * ∏ w, l w (y w)) *
        (if ∀ w, w ≠ v → x w = y w then 1 else 0) := fun y ↦ by ring
  rw [Finset.sum_congr rfl fun y _ ↦ hre y,
    sum_agree_away' x v (fun y ↦ d v (x v) (y v) * ∏ w, l w (y w))]
  simp_rw [prod_update, Function.update_self]
  calc ∑ b, d v (x v) b * (l v b * ∏ w ∈ Finset.univ.erase v, l w (x w))
      = (∏ w ∈ Finset.univ.erase v, l w (x w)) * ∑ b, d v (x v) b * l v b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = 0 := by rw [hl, mul_zero]

omit [∀ v, DecidableEq (C v)] in
/-- The pairing of product vectors is the product of the pairings. -/
theorem sum_prod_mul_prod (c l : ∀ v, C v → k) :
    ∑ x : ∀ v, C v, (∏ w, c w (x w)) * ∏ w, l w (x w) = ∏ w, ∑ a, c w a * l w a := by
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.prod_mul_distrib).symm

end JainFirst.Unconditional.PSS
