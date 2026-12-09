module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

/-!
# Finite algebra of parity-marked counts

A parity mark adds by XOR when two strips are glued. This file proves the
resulting finite convolution identity and the commuting-operator consequence
in any characteristic-two ring, including matrix rings. It introduces no
new geometric moduli spaces or coefficient extensions.
-/

namespace JainFirst.Pairwise.ParityMarkedCounts

open scoped BigOperators

variable {R : Type*} [Ring R]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sum of terms with even mark. -/
def evenPart (a : ι → R) (p : ι → Bool) : R := ∑ i, if p i then 0 else a i

/-- Sum of terms with odd mark. -/
def oddPart (a : ι → R) (p : ι → Bool) : R := ∑ i, if p i then a i else 0

/-- Partition the actual finite count, rather than assuming a decomposition. -/
theorem total_eq_even_add_odd (a : ι → R) (p : ι → Bool) :
    ∑ i, a i = evenPart a p + oddPart a p := by
  rw [evenPart, oddPart, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases p i <;> simp

/-- Odd parity in a glued pair means exactly one constituent has odd parity. -/
theorem odd_product (a : ι → R) (b : κ → R) (p : ι → Bool) (q : κ → Bool) :
    (∑ i, ∑ j, if Bool.xor (p i) (q j) then a i * b j else 0) =
      evenPart a p * oddPart b q + oddPart a p * evenPart b q := by
  simp only [evenPart, oddPart]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases p i <;> cases q j <;> simp

/-- The odd boundary identity makes the odd-count operator commute
with the full count in characteristic two. -/
theorem commute_of_odd_boundary [CharP R 2] (D₀ D₁ : R)
    (h : D₀ * D₁ + D₁ * D₀ = 0) :
    (D₀ + D₁) * D₁ = D₁ * (D₀ + D₁) := by
  have hcomm : D₀ * D₁ = D₁ * D₀ := by
    have hneg := add_eq_zero_iff_eq_neg.mp h
    simpa only [CharTwo.neg_eq] using hneg
  simp only [add_mul, mul_add, hcomm]

/-- Literal finite-count version, after the marked compactification
has shown that the odd broken boundary count is zero. -/
theorem commute_of_marked_square_zero [CharP R 2] (a : ι → R) (p : ι → Bool)
    (h : (∑ i, ∑ j, if Bool.xor (p i) (p j) then a i * a j else 0) = 0) :
    (∑ i, a i) * oddPart a p = oddPart a p * (∑ i, a i) := by
  rw [odd_product] at h
  rw [total_eq_even_add_odd]
  exact commute_of_odd_boundary _ _ h

/-- The two local arcs have opposite parity, so exactly one contributes. -/
theorem local_pair_mark (a : R) (p : Bool) :
    (if p then a else 0) + (if !p then a else 0) = a := by
  cases p <;> simp

/-- The two first-factor hemisphere bubbles both have odd parity
and equal weights, so they cancel. -/
theorem equal_bubble_marks_cancel [CharP R 2] (a : R) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

end JainFirst.Pairwise.ParityMarkedCounts
