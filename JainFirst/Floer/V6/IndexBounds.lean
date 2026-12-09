module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Arity-dependent index bookkeeping

These are arithmetic consequences of an explicitly supplied degree/index formula.
They do not prove that formula for native moduli, regularity, or emptiness. In
particular a bubble of arbitrary positive Maslov index can still be a boundary
face; regularity at index −1 alone does not exclude all such faces.
-/

public noncomputable section

open scoped BigOperators

namespace JainFirst.Floer.V6

/-- The degree formula bounds the Maslov index in terms of arity and dimension.
The index formula and the input/output degree bounds are explicit premises. -/
theorem maslov_le_arity_bound {r : ℕ} {n μ y d : ℤ} (x : Fin r → ℤ)
    (hx : ∀ i, x i ≤ n) (hy : 0 ≤ y)
    (hindex : y = (∑ i, x i) + 2 - r - μ + d) :
    μ ≤ (r : ℤ) * (n - 1) + 2 + d := by
  have hs : (∑ i, x i) ≤ (r : ℤ) * n := by
    calc
      (∑ i, x i) ≤ ∑ _i : Fin r, n := Finset.sum_le_sum fun i _ ↦ hx i
      _ = (r : ℤ) * n := by simp
  nlinarith

/-- Rigid r-input pearls allow Maslov index up to r(n−1)+2. -/
theorem rigid_maslov_le_arity_bound {r : ℕ} {n μ y : ℤ} (x : Fin r → ℤ)
    (hx : ∀ i, x i ≤ n) (hy : 0 ≤ y)
    (hindex : y = (∑ i, x i) + 2 - r - μ) :
    μ ≤ (r : ℤ) * (n - 1) + 2 := by
  simpa using maslov_le_arity_bound x hx hy (d := 0) (by simpa using hindex)

/-- One-dimensional r-input pearls allow Maslov index up to r(n−1)+3. -/
theorem oneDimensional_maslov_le_arity_bound {r : ℕ} {n μ y : ℤ} (x : Fin r → ℤ)
    (hx : ∀ i, x i ≤ n) (hy : 0 ≤ y)
    (hindex : y = (∑ i, x i) + 2 - r - μ + 1) :
    μ ≤ (r : ℤ) * (n - 1) + 3 := by
  have h := maslov_le_arity_bound x hx hy hindex
  linarith

/-- Forgetting a positive-Maslov bubble leaves a negative-dimensional stable main problem. -/
theorem bubble_main_dimension_neg {μ : ℤ} (hμ : 2 ≤ μ) : 1 - μ < 0 := by
  omega

/-- Higher Maslov index does not increase the formal boundary codimension. -/
theorem disc_bubble_boundary_dimension (n μ : ℤ) :
    ((1 - μ) + 1) + (n + μ - 2) - n = 0 := by
  ring

/-- The analogous sphere-bubble stratum has virtual dimension −1. -/
theorem sphere_bubble_boundary_dimension (n c : ℤ) :
    ((1 - 2 * c) + 2) + (2 * n + 2 * c - 4) - 2 * n = -1 := by
  ring

end JainFirst.Floer.V6
