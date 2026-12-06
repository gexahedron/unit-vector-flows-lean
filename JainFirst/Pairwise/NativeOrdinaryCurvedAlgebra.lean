module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Finite broken and disc ends of an ordinary curved differential

The boundary carrier is a disjoint union of all composable rigid pairs and
the two full disc fibres on a stationary diagonal.  Its finite weighted sum
is computed directly as the matrix square plus the diagonal disc counts.
Consequently geometric cancellation of this precise boundary, rather than
an assumed matrix-square identity, gives the curved differential identity.

This file is finite algebra only.  It constructs no moduli compactification
and does not assert that a prescribed boundary list exhausts geometric ends.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra

variable {X R : Type*} [Fintype X] [CommRing R]
  (Strip : X → X → Type*) [∀ x y, Fintype (Strip x y)]
  (Lower Upper : X → Type*) [∀ x, Fintype (Lower x)] [∀ x, Fintype (Upper x)]

/-- All composable rigid pairs.  The outgoing component is written first,
matching row-times-column order in the count matrix. -/
abbrev Broken (input output : X) :=
  Σ middle : X, Strip middle output × Strip input middle

/-- A disc end exists only on the diagonal and retains the entire lower
or upper evaluation fibre at the same input chord. -/
abbrev DiscEnd (input output : X) :=
  {_d : Lower input ⊕ Upper input // input = output}

/-- The complete proposed codimension-one list for one ordinary fibre. -/
abbrev Boundary (input output : X) :=
  Broken Strip input output ⊕ DiscEnd Lower Upper input output

variable (strip : ∀ {x y}, Strip x y → R)
  (lower : ∀ x, Lower x → R) (upper : ∀ x, Upper x → R)

/-- The count on the full finite rigid carriers, in native matrix order. -/
def matrix : Matrix X X R := fun output input ↦ ∑ u : Strip input output, strip u

/-- Each broken end has the product of its two original component weights. -/
def brokenWeight {input output : X} (b : Broken Strip input output) : R :=
  strip b.2.1 * strip b.2.2

/-- The disc weight is evaluated on the actual lower or upper disc label. -/
def discWeight {input output : X} (d : DiscEnd Lower Upper input output) : R :=
  Sum.elim (lower input) (upper input) d.val

/-- Weights on the disjoint union retain the two distinct face types. -/
def boundaryWeight {input output : X}
    (b : Boundary Strip Lower Upper input output) : R :=
  Sum.elim (brokenWeight Strip strip) (discWeight Lower Upper lower upper) b

/-- Summing all composable pairs is exactly matrix multiplication. -/
theorem sum_brokenWeight (input output : X) :
    (∑ b : Broken Strip input output, brokenWeight Strip strip b) =
      (matrix Strip strip * matrix Strip strip) output input := by
  simp only [brokenWeight, matrix, Fintype.sum_sigma, Fintype.sum_prod_type,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro middle _hm
  exact Finset.sum_comm

/-- A diagonal subtype contributes its entire carrier on the diagonal
and contributes nothing for distinct full chord ends. -/
theorem sum_diagonal_subtype {A : Type*} [Fintype A] (p : Prop) (w : A → R) :
    (∑ a : {_a : A // p}, w a.val) = if p then ∑ a : A, w a else 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact (Equiv.subtypeUnivEquiv (fun _ : A ↦ hp)).sum_comp w
  · let : IsEmpty {_a : A // p} := ⟨fun a ↦ hp a.property⟩
    simp [hp]

omit [Fintype X] in
/-- The full disc-face sum is precisely the diagonal sum of the two
untruncated evaluation-fibre counts. -/
theorem sum_discWeight (input output : X) :
    (∑ d : DiscEnd Lower Upper input output, discWeight Lower Upper lower upper d) =
      if input = output then
        (∑ d : Lower input, lower input d) + (∑ d : Upper input, upper input d)
      else 0 := by
  rw [show (∑ d : DiscEnd Lower Upper input output,
      discWeight Lower Upper lower upper d) =
    ∑ d : {d : Lower input ⊕ Upper input // input = output},
      Sum.elim (lower input) (upper input) d.val from rfl]
  rw [sum_diagonal_subtype]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The exact boundary expansion, before imposing any geometric parity. -/
theorem sum_boundaryWeight (input output : X) :
    (∑ b : Boundary Strip Lower Upper input output,
      boundaryWeight Strip Lower Upper strip lower upper b) =
      (matrix Strip strip * matrix Strip strip) output input +
        if input = output then
          (∑ d : Lower input, lower input d) + (∑ d : Upper input, upper input d)
        else 0 := by
  rw [show (∑ b : Boundary Strip Lower Upper input output,
      boundaryWeight Strip Lower Upper strip lower upper b) =
    (∑ b : Broken Strip input output, brokenWeight Strip strip b) +
      ∑ d : DiscEnd Lower Upper input output, discWeight Lower Upper lower upper d
    by exact Fintype.sum_sum_type _]
  rw [sum_brokenWeight, sum_discWeight]

/-- Boundary cancellation gives the curved entry formula in
characteristic two; the matrix square is not a premise. -/
theorem matrix_square_entry_of_boundary_zero [CharP R 2] (input output : X)
    (hboundary : (∑ b : Boundary Strip Lower Upper input output,
      boundaryWeight Strip Lower Upper strip lower upper b) = 0) :
    (matrix Strip strip * matrix Strip strip) output input =
      if input = output then
        (∑ d : Lower input, lower input d) + (∑ d : Upper input, upper input d)
      else 0 := by
  rw [sum_boundaryWeight] at hboundary
  exact CharTwo.add_eq_zero.mp hboundary

/-- The curved matrix identity retains the two complete disc counts at
each original generator.  Constancy of a potential is not assumed. -/
theorem matrix_square_of_boundary_zero [CharP R 2]
    (hboundary : ∀ input output, (∑ b : Boundary Strip Lower Upper input output,
      boundaryWeight Strip Lower Upper strip lower upper b) = 0) :
    matrix Strip strip * matrix Strip strip = Matrix.diagonal (fun input ↦
      (∑ d : Lower input, lower input d) + (∑ d : Upper input, upper input d)) := by
  ext output input
  rw [matrix_square_entry_of_boundary_zero Strip Lower Upper strip lower upper
    input output (hboundary input output)]
  by_cases h : input = output
  · subst output
    simp
  · simp [Matrix.diagonal, h, Ne.symm h]

end JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra
