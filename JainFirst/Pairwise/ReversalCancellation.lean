module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

@[expose] public section

/-!
# Antipodal reversal and a parity operator

The ordered generators are `(M₊, m₊, M₋, m₋)`, with columns as inputs.
Only two continuation columns and two entries of the parity operator are
used. The other entries of both operators remain arbitrary. There are no
analytic axioms in this file.
-/

namespace JainFirst.Pairwise.ReversalCancellation

variable {R : Type*} [CommRing R] [IsDomain R]

def differential (ePos eNeg s₁ s₂ s₃ s₄ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, ePos, s₄, 0;
     0, 0, 0, s₃;
     s₂, 0, 0, eNeg;
     0, s₁, 0, 0]

def reverseIndex : Fin 4 → Fin 4 := ![1, 0, 3, 2]

def reversal (D : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  D.transpose.submatrix reverseIndex reverseIndex

omit [IsDomain R] in
theorem reversal_differential (ePos eNeg s₁ s₂ s₃ s₄ : R) :
    reversal (differential ePos eNeg s₁ s₂ s₃ s₄) =
      differential ePos eNeg s₄ s₃ s₂ s₁ := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

omit [IsDomain R] in
/-- The two columns corresponding to the maxima suffice. -/
theorem relation_of_reversal_continuation
    (ePos eNeg s₁ s₂ s₃ s₄ cPos cNeg : R)
    (F : Matrix (Fin 4) (Fin 4) R)
    (hPos : ∀ i, F i 0 = if i = 0 then cPos else 0)
    (hNeg : ∀ i, F i 2 = if i = 2 then cNeg else 0)
    (hC : differential ePos eNeg s₁ s₂ s₃ s₄ * F =
      F * reversal (differential ePos eNeg s₁ s₂ s₃ s₄)) :
    cPos * s₂ = cNeg * s₃ := by
  rw [reversal_differential] at hC
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A 2 0) hC
  simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, hPos, hNeg, mul_comm]
    using h

/-- Square zero, reversal continuation, and a commuting parity count force
the entire differential to vanish. No support condition on `Q` is needed. -/
theorem differential_eq_zero
    (ePos eNeg s₁ s₂ s₃ s₄ cPos cNeg : R)
    (Q : Matrix (Fin 4) (Fin 4) R)
    (hD : differential ePos eNeg s₁ s₂ s₃ s₄ *
      differential ePos eNeg s₁ s₂ s₃ s₄ = 0)
    (hQ : differential ePos eNeg s₁ s₂ s₃ s₄ * Q =
      Q * differential ePos eNeg s₁ s₂ s₃ s₄)
    (hRev : cPos * s₂ = cNeg * s₃)
    (hcPos : cPos ≠ 0) (hcNeg : cNeg ≠ 0)
    (hu : Q 1 0 ≠ 0) (hv : Q 3 2 ≠ 0) :
    differential ePos eNeg s₁ s₂ s₃ s₄ = 0 := by
  have hProd : s₁ * s₃ = 0 := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A 3 3) hD
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ] using h
  have hParityPos : Q 1 0 * s₁ = Q 3 2 * s₂ := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A 3 0) hQ
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm] using h
  have hParityNeg : Q 3 2 * s₃ = Q 1 0 * s₄ := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A 1 2) hQ
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm] using h
  have hs₂ : s₂ = 0 := by
    rcases mul_eq_zero.mp hProd with hs₁ | hs₃
    · exact (mul_eq_zero.mp (show Q 3 2 * s₂ = 0 by
        simpa [hs₁] using hParityPos.symm)).resolve_left hv
    · exact (mul_eq_zero.mp (show cPos * s₂ = 0 by
        simpa [hs₃] using hRev)).resolve_left hcPos
  have hs₁ : s₁ = 0 := (mul_eq_zero.mp (show Q 1 0 * s₁ = 0 by
    simpa [hs₂] using hParityPos)).resolve_left hu
  have hs₃ : s₃ = 0 := (mul_eq_zero.mp (show cNeg * s₃ = 0 by
    simpa [hs₂] using hRev.symm)).resolve_left hcNeg
  have hs₄ : s₄ = 0 := (mul_eq_zero.mp (show Q 1 0 * s₄ = 0 by
    simpa [hs₃] using hParityNeg.symm)).resolve_left hu
  have hePos : ePos = 0 := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A 0 0) hQ
    have hz : ePos * Q 1 0 = 0 := by
      simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, hs₂, hs₄] using h
    exact (mul_eq_zero.mp hz).resolve_right hu
  have heNeg : eNeg = 0 := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R => A 2 2) hQ
    have hz : eNeg * Q 3 2 = 0 := by
      simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, hs₂, hs₄] using h
    exact (mul_eq_zero.mp hz).resolve_right hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [differential, hePos, heNeg, hs₁, hs₂, hs₃, hs₄]

/-- This packages the conclusion with only the geometric matrix identities
and the two continuation columns as inputs. -/
theorem zero_of_square_reversal_and_parity
    (ePos eNeg s₁ s₂ s₃ s₄ cPos cNeg : R)
    (F Q : Matrix (Fin 4) (Fin 4) R)
    (hPos : ∀ i, F i 0 = if i = 0 then cPos else 0)
    (hNeg : ∀ i, F i 2 = if i = 2 then cNeg else 0)
    (hD : differential ePos eNeg s₁ s₂ s₃ s₄ *
      differential ePos eNeg s₁ s₂ s₃ s₄ = 0)
    (hC : differential ePos eNeg s₁ s₂ s₃ s₄ * F =
      F * reversal (differential ePos eNeg s₁ s₂ s₃ s₄))
    (hQ : differential ePos eNeg s₁ s₂ s₃ s₄ * Q =
      Q * differential ePos eNeg s₁ s₂ s₃ s₄)
    (hcPos : cPos ≠ 0) (hcNeg : cNeg ≠ 0)
    (hu : Q 1 0 ≠ 0) (hv : Q 3 2 ≠ 0) :
    differential ePos eNeg s₁ s₂ s₃ s₄ = 0 :=
  differential_eq_zero ePos eNeg s₁ s₂ s₃ s₄ cPos cNeg Q hD hQ
    (relation_of_reversal_continuation ePos eNeg s₁ s₂ s₃ s₄ cPos cNeg F hPos hNeg hC)
    hcPos hcNeg hu hv

end JainFirst.Pairwise.ReversalCancellation
