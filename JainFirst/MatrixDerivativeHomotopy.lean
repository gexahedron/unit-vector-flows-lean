module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Differentiating the curvature identity

For a finite matrix factorization d² = W I, differentiating coefficientwise
makes the derivative of W nullhomotopic: d δ(d) + δ(d) d = δ(W) I.
The derivative is an actual additive map satisfying Leibniz. No geometry,
completion, tensor product, or characteristic assumption is used.
-/

@[expose] public section

namespace MatrixDerivativeHomotopy

variable {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem map_mul_leibniz (δ : R →+ R)
    (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (A B : Matrix n n R) :
    (A * B).map δ = A.map δ * B + A * B.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hδ,
    Matrix.add_apply, Finset.sum_add_distrib]

theorem map_scalar (δ : R →+ R) (w : R) :
    (Matrix.scalar n w).map δ = Matrix.scalar n (δ w) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal, hij]

/-- The odd matrix δ(d) is an explicit nullhomotopy for δ(W). -/
theorem derivative_nullhomotopy (δ : R →+ R)
    (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (d : Matrix n n R) (w : R) (hd : d * d = Matrix.scalar n w) :
    d * d.map δ + d.map δ * d = Matrix.scalar n (δ w) := by
  have h := congrArg (fun A : Matrix n n R => A.map δ) hd
  rw [map_mul_leibniz δ hδ, map_scalar] at h
  simpa only [add_comm] using h
