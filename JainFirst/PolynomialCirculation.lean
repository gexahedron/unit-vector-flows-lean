module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Polynomial encoding of finitely many circulations

Given a family `c j` with `c j j` nonzero, distinct powers of one
indeterminate encode their linear combination without cancellation.
Every finite zero-sum relation satisfied by each `c j` is preserved.
Embedding the resulting nonzero polynomials into the rational function
field yields nonzero field values satisfying the same relations.

For a loopless bridgeless finite graph, index its edges by `Fin m` and
choose for each edge a circuit containing it. Their characteristic
vectors over `ZMod 2` supply `c`, with diagonal values one and the
vertex-incidence zero-sum relations. This file verifies the algebraic
encoding, not the graph-theoretic existence of those circuits.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Polynomial

namespace PolynomialCirculation

variable {k : Type*} [Field k] {m : ℕ}

/-- Distinct monomial degrees retain each circuit coefficient. -/
def encoded (c : Fin m → Fin m → k) (e : Fin m) : k[X] :=
  ∑ j : Fin m, Polynomial.monomial (j : ℕ) (c j e)

@[simp]
theorem coeff_encoded (c : Fin m → Fin m → k) (e j : Fin m) :
    (encoded c e).coeff (j : ℕ) = c j e := by
  classical
  simp [encoded, Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj]

/-- The coefficient belonging to the chosen circuit detects nonvanishing. -/
theorem encoded_ne_zero (c : Fin m → Fin m → k) (e : Fin m)
    (he : c e e ≠ 0) : encoded c e ≠ 0 := by
  intro h
  have hc := congrArg (fun p : k[X] => p.coeff (e : ℕ)) h
  exact he (by simpa using hc)

/-- A zero-sum relation satisfied by every input vector survives encoding. -/
theorem sum_encoded_eq_zero (c : Fin m → Fin m → k) (s : Finset (Fin m))
    (h : ∀ j : Fin m, ∑ e ∈ s, c j e = 0) :
    ∑ e ∈ s, encoded c e = 0 := by
  classical
  simp only [encoded]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← map_sum, h j]
  simp

/-- The same explicit values, now in the rational function field. -/
def rationalEncoded (c : Fin m → Fin m → k) (e : Fin m) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (encoded c e)

theorem rationalEncoded_ne_zero (c : Fin m → Fin m → k) (e : Fin m)
    (he : c e e ≠ 0) : rationalEncoded c e ≠ 0 :=
  RatFunc.algebraMap_ne_zero (encoded_ne_zero c e he)

theorem sum_rationalEncoded_eq_zero (c : Fin m → Fin m → k)
    (s : Finset (Fin m)) (h : ∀ j : Fin m, ∑ e ∈ s, c j e = 0) :
    ∑ e ∈ s, rationalEncoded c e = 0 := by
  classical
  simpa only [rationalEncoded, map_sum, map_zero] using
    congrArg (algebraMap k[X] (RatFunc k)) (sum_encoded_eq_zero c s h)

/-- One fixed characteristic-two field suffices for every finite family. -/
theorem exists_nowhere_zero_rational_encoding
    (c : Fin m → Fin m → ZMod 2) (hc : ∀ e, c e e = 1) :
    ∃ f : Fin m → RatFunc (ZMod 2),
      (∀ e, f e ≠ 0) ∧
      (∀ s : Finset (Fin m),
        (∀ j : Fin m, ∑ e ∈ s, c j e = 0) → ∑ e ∈ s, f e = 0) := by
  refine ⟨rationalEncoded c, ?_, fun s hs => sum_rationalEncoded_eq_zero c s hs⟩
  intro e
  apply rationalEncoded_ne_zero
  simp [hc e]

end PolynomialCirculation
