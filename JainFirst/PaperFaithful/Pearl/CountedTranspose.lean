module

public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import Mathlib.Data.Matrix.Mul

/-! Converting finite homological counts to cohomological matrices transposes
the generator indices. The physical configurations and their integral classes
are retained, so the coefficient character is unchanged. -/

public noncomputable section

open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false

namespace MapFamily

variable {I J Λ : Type} (D : MapFamily I J Λ)

/-- Change the direction of the counted matrix, keeping the very same
configuration and relative class. This does not reverse a geometric surface. -/
@[expose] def transpose : MapFamily J I Λ where
  moduli j i := D.moduli i j
  relClass j i := D.relClass i j

theorem transpose_finiteFibres (h : D.FiniteFibres) : D.transpose.FiniteFibres :=
  fun j i ↦ h i j

theorem transpose_transpose : D.transpose.transpose = D := by
  cases D
  rfl

variable [AddCommMonoid Λ] {R : Type} [CommRing R]

/-- The actual class-weighted generator matrix of a counted family. -/
def countMatrix (hf : D.FiniteFibres)
    (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R) : Matrix J I R := by
  let : ∀ i j, Finite (D.moduli i j) := hf
  exact fun j i ↦ φ (Floer.modTwoClassCount (D.relClass i j))

theorem countMatrix_transpose (hf : D.FiniteFibres)
    (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R) :
    D.transpose.countMatrix (D.transpose_finiteFibres hf) φ = (D.countMatrix hf φ).transpose := by
  rfl

variable [Fintype I] [Fintype J]

/-- The matrix conversion is the transpose of the actual count map. In
particular, its entries use the original character, with no inversion. -/
theorem map_transpose_entry (hf : D.FiniteFibres)
    (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R) (i : I) (j : J) :
    D.transpose.map (D.transpose_finiteFibres hf) φ (Finsupp.single j 1) i =
      D.map hf φ (Finsupp.single i 1) j := by
  rw [map_entry, map_entry]
  rfl

end MapFamily

section Identities

variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]

/-- A homological chain equation becomes the cohomological chain equation
with the map direction reversed. -/
theorem transpose_counted_chainEquation
    (dP : Matrix I I R) (dF : Matrix J J R) (f : Matrix J I R)
    (h : f * dP = dF * f) :
    f.transpose * dF.transpose = dP.transpose * f.transpose := by
  simpa only [Matrix.transpose_mul] using (congrArg Matrix.transpose h).symm

/-- The pearl-side inverse-homotopy equation survives transposition.
This applies before or after the same relative-character specialization. -/
theorem transpose_counted_retractionEquation
    [DecidableEq I]
    (dP H : Matrix I I R) (f : Matrix J I R) (g : Matrix I J R)
    (h : g * f = dP * H + H * dP + 1) :
    f.transpose * g.transpose =
      dP.transpose * H.transpose + H.transpose * dP.transpose + 1 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, add_comm]
    using congrArg Matrix.transpose h

end Identities

end JainFirst.PaperFaithful.Pearl
