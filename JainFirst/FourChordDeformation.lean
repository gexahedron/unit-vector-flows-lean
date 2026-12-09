module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-!
# A four-generator differential over dual numbers

The columns are the sources and the rows are the targets.  The three
classical adjacent coefficients are the square-zero element `eps`; the
four remaining entries are arbitrary dual numbers.  Squaring to zero
forces all four remaining coefficients to have zero scalar part.

This file proves only the finite algebraic implication.  Identifying this
matrix with an actual counted Floer differential, including its three
classical coefficients, remains geometric input.
-/

@[expose] public section

namespace FourChordDeformation

open TrivSqZeroExt
open scoped DualNumber

variable {K : Type*} [CommRing K]

/-- The index-compatible four-generator differential. -/
def differential (A B C E : DualNumber K) : Matrix (Fin 4) (Fin 4) (DualNumber K) :=
  !![0, A, 0, E;
     ε, 0, B, 0;
     0, ε, 0, C;
     0, 0, ε, 0]

/-- Four entries of the square detect the scalar parts of every unknown
coefficient. No characteristic assumption is needed for this implication. -/
theorem scalar_parts_eq_zero (A B C E : DualNumber K)
    (h : differential A B C E * differential A B C E = 0) :
    A.fst = 0 ∧ B.fst = 0 ∧ C.fst = 0 ∧ E.fst = 0 := by
  have hA := congrArg (fun M : Matrix (Fin 4) (Fin 4) (DualNumber K) =>
    (M 0 0).snd) h
  have ha : A.fst = 0 := by
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ] using hA
  have hB := congrArg (fun M : Matrix (Fin 4) (Fin 4) (DualNumber K) =>
    (M 1 1).snd) h
  have hb : B.fst = 0 := by
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, ha] using hB
  have hC := congrArg (fun M : Matrix (Fin 4) (Fin 4) (DualNumber K) =>
    (M 2 2).snd) h
  have hc : C.fst = 0 := by
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, hb] using hC
  have hE := congrArg (fun M : Matrix (Fin 4) (Fin 4) (DualNumber K) =>
    (M 0 2).snd) h
  have he : E.fst = 0 := by
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, ha, hb] using hE
  exact ⟨ha, hb, hc, he⟩

/-- Specializing `eps` to zero kills the entire differential, entry by entry.
This is specialization of a matrix, not a claim about base change of homology. -/
theorem specialized_differential_eq_zero (A B C E : DualNumber K)
    (h : differential A B C E * differential A B C E = 0) :
    (fun i j => (differential A B C E i j).fst) =
      (0 : Matrix (Fin 4) (Fin 4) K) := by
  obtain ⟨ha, hb, hc, he⟩ := scalar_parts_eq_zero A B C E h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [differential, ha, hb, hc, he]

/-- In characteristic two `1 + eps` is an involution, so it can be the
monodromy assigned to the generator of the double-cover group. -/
theorem one_add_eps_sq [CharP K 2] : (1 + (ε : DualNumber K)) ^ 2 = 1 := by
  apply TrivSqZeroExt.ext <;> simp [pow_two, CharTwo.add_self_eq_zero]

end FourChordDeformation
