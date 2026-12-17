module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

@[expose] public section

/-!
# Involution cancellation for torus disc counts

A fixed-point-free involution preserving weights cancels a finite count
in characteristic two, separately in every invariant marking class.
The Maslov/winding period identities rule out a fixed class of index two.
The geometric application uses simultaneous antipodal composition and
domain conjugation.
-/

namespace JainFirst.Pairwise.TorusInvolutionCancellation

open scoped BigOperators

variable {ι R : Type*} [Ring R] [CharP R 2]

/-- The existing finite-involution theorem applied to equal weights
in characteristic two. -/
theorem sum_eq_zero (s : Finset ι) (r : ι → ι) (weight : ι → R)
    (hmem : ∀ a ∈ s, r a ∈ s)
    (hinv : ∀ a ∈ s, r (r a) = a)
    (hfree : ∀ a ∈ s, r a ≠ a)
    (hweight : ∀ a ∈ s, weight (r a) = weight a) :
    ∑ a ∈ s, weight a = 0 := by
  apply Finset.sum_involution (fun a _ => r a)
  · intro a ha
    rw [hweight a ha]
    exact CharTwo.add_self_eq_zero _
  · intro a ha _
    exact hfree a ha
  · exact hmem
  · exact hinv

/-- Cancellation persists after selecting any invariant marking class.
No classification of the underlying geometric classes is assumed. -/
theorem marked_sum_eq_zero {β : Type*} [DecidableEq β]
    (s : Finset ι) (r : ι → ι) (weight : ι → R) (mark : ι → β) (b : β)
    (hmem : ∀ a ∈ s, r a ∈ s)
    (hinv : ∀ a ∈ s, r (r a) = a)
    (hfree : ∀ a ∈ s, r a ≠ a)
    (hweight : ∀ a ∈ s, weight (r a) = weight a)
    (hmark : ∀ a ∈ s, mark (r a) = mark a) :
    ∑ a ∈ s.filter (fun a => mark a = b), weight a = 0 := by
  apply sum_eq_zero
  · intro a ha
    obtain ⟨has, ham⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hmem a has, (hmark a has).trans ham⟩
  · intro a ha
    exact hinv a (Finset.mem_filter.mp ha).1
  · intro a ha
    exact hfree a (Finset.mem_filter.mp ha).1
  · intro a ha
    exact hweight a (Finset.mem_filter.mp ha).1

/-- Coordinate capping identities and total Maslov index two exclude
zero boundary winding. No relative-homology presentation is needed. -/
theorem winding_ne_zero {J : Type*} [Fintype J]
    (μ w d : J → ℤ)
    (hperiod : ∀ j, μ j = 2 * w j + 4 * d j)
    (hmaslov : ∑ j, μ j = 2) : w ≠ 0 := by
  intro hw
  have hw' (j : J) : w j = 0 := congrFun hw j
  have hsum : ∑ j, μ j = 4 * ∑ j, d j := by
    simp only [hperiod, hw', mul_zero, zero_add, Finset.mul_sum]
  omega

/-- A winding vector reversed by the involution cannot be fixed when the
total Maslov index is two. -/
theorem winding_ne_neg {J : Type*} [Fintype J]
    (μ w d : J → ℤ)
    (hperiod : ∀ j, μ j = 2 * w j + 4 * d j)
    (hmaslov : ∑ j, μ j = 2) : w ≠ -w := by
  intro h
  apply winding_ne_zero μ w d hperiod hmaslov
  funext j
  change w j = 0
  have hj : w j = -w j := congrFun h j
  omega

end JainFirst.Pairwise.TorusInvolutionCancellation
