module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NoncommRing

/-!
# Correcting a contracting homotopy by a finite geometric sum

For a square-zero endomorphism `d`, an approximate contraction `h` has defect
`1 - (d*h+h*d)`. If that defect is nilpotent, a finite geometric sum corrects
`h` to an actual contraction.
-/

@[expose] public section

namespace FiniteContractionCorrection

variable {A : Type*} [Ring A]

theorem defect_commutes {d h : A} (hd : d * d = 0) :
    Commute d (1 - (d * h + h * d)) := by
  change d * (1 - (d * h + h * d)) = (1 - (d * h + h * d)) * d
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_add, add_mul,
    ← mul_assoc d d, mul_assoc h d, hd, zero_mul, mul_zero, zero_add, add_zero,
    mul_assoc]

/-- A nilpotent contraction defect can be removed by a finite formula. -/
theorem corrected_contraction {d h : A} (hd : d * d = 0) (n : ℕ)
    (hn : (1 - (d * h + h * d)) ^ n = 0) :
    let s := ∑ i ∈ Finset.range n, (1 - (d * h + h * d)) ^ i
    d * (h * s) + (h * s) * d = 1 := by
  dsimp only
  let a := 1 - (d * h + h * d)
  have hc : Commute d a := defect_commutes hd
  have hs : Commute d (∑ i ∈ Finset.range n, a ^ i) :=
    Commute.sum_right _ _ _ (fun i _ => hc.pow_right i)
  change d * (h * _) + (h * _) * d = 1
  calc
    d * (h * ∑ i ∈ Finset.range n, a ^ i) +
        (h * ∑ i ∈ Finset.range n, a ^ i) * d =
        (d * h + h * d) * ∑ i ∈ Finset.range n, a ^ i := by
          rw [add_mul, mul_assoc d h, mul_assoc h d, mul_assoc h _ d, hs.eq]
    _ = (1 - a) * ∑ i ∈ Finset.range n, a ^ i := by
      congr 1
      dsimp [a]
      noncomm_ring
    _ = 1 - a ^ n := mul_neg_geom_sum a n
    _ = 1 := by change 1 - (1 - (d * h + h * d)) ^ n = 1; rw [hn, sub_zero]

end FiniteContractionCorrection
