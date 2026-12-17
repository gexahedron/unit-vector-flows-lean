module

public import JainFirst.Pairwise.ReversalCancellation

/-!
# Vertex cancellation under a semilinear interchange

Once same-circle entries vanish, the symplectic permutation of the two
clean circles relates the two directions in each remaining block. Square
zero and the absence of zero divisors then kill both blocks. No marked
count or operator is required.
-/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.SemilinearVertexCancellation

open ReversalCancellation

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The permutation induced by interchanging the two clean circles. -/
def swapIndex : Fin 4 → Fin 4 := ![2, 3, 0, 1]

/-- Permute generators and apply the coefficient automorphism, without
reversing the direction of a strip. -/
def swapMatrix (σ : R ≃+* R) (D : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  (D.map σ).submatrix swapIndex swapIndex

omit [IsDomain R] in
/-- The minimum-to-minimum coordinate of the semilinear diagonal gauge. -/
theorem scalar_swap_min_of_diagonal_gauge (σ : R ≃+* R)
    (s₁ s₂ s₃ s₄ : R) (g : Fin 4 → Rˣ)
    (h : differential 0 0 s₁ s₂ s₃ s₄ * Matrix.diagonal (fun i ↦ (g i : R)) =
      Matrix.diagonal (fun i ↦ (g i : R)) *
        swapMatrix σ (differential 0 0 s₁ s₂ s₃ s₄)) :
    (g 3 : R) * s₃ = (g 1 : R) * σ s₁ := by
  have hij := congrArg (fun A : Matrix (Fin 4) (Fin 4) R ↦ A 1 3) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  simpa [differential, swapMatrix, swapIndex, mul_comm] using hij

omit [IsDomain R] in
/-- The maximum-to-maximum coordinate of the same gauge identity. -/
theorem scalar_swap_max_of_diagonal_gauge (σ : R ≃+* R)
    (s₁ s₂ s₃ s₄ : R) (g : Fin 4 → Rˣ)
    (h : differential 0 0 s₁ s₂ s₃ s₄ * Matrix.diagonal (fun i ↦ (g i : R)) =
      Matrix.diagonal (fun i ↦ (g i : R)) *
        swapMatrix σ (differential 0 0 s₁ s₂ s₃ s₄)) :
    (g 2 : R) * s₄ = (g 0 : R) * σ s₂ := by
  have hij := congrArg (fun A : Matrix (Fin 4) (Fin 4) R ↦ A 0 2) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  simpa [differential, swapMatrix, swapIndex, mul_comm] using hij

/-- A semilinear pair with product zero vanishes over a domain. -/
theorem pair_eq_zero_of_semilinear_swap (σ : R ≃+* R)
    (a b : R) (c d : Rˣ) (hprod : a * b = 0)
    (hswap : (c : R) * b = (d : R) * σ a) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    rcases mul_eq_zero.mp hprod with ha | hb
    · exact ha
    · have hσ : σ a = 0 :=
        (mul_eq_zero.mp (show (d : R) * σ a = 0 by
          simpa [hb] using hswap.symm)).resolve_left d.ne_zero
      exact σ.injective (hσ.trans (map_zero σ).symm)
  exact ⟨ha, (mul_eq_zero.mp (show (c : R) * b = 0 by
    simpa [ha] using hswap)).resolve_left c.ne_zero⟩

/-- The two semilinear relations and ordinary square zero kill the four
cross-circle coefficients. No information about marked strips is an input. -/
theorem differential_eq_zero_of_semilinear_swap (σ : R ≃+* R)
    (s₁ s₂ s₃ s₄ : R) (c₁ c₂ c₃ c₄ : Rˣ)
    (hD : differential 0 0 s₁ s₂ s₃ s₄ * differential 0 0 s₁ s₂ s₃ s₄ = 0)
    (hMin : (c₃ : R) * s₃ = (c₁ : R) * σ s₁)
    (hMax : (c₄ : R) * s₄ = (c₂ : R) * σ s₂) :
    differential 0 0 s₁ s₂ s₃ s₄ = 0 := by
  have hProdMin : s₁ * s₃ = 0 := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R ↦ A 3 3) hD
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ] using h
  have hProdMax : s₂ * s₄ = 0 := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) R ↦ A 2 2) hD
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ] using h
  obtain ⟨hs₁, hs₃⟩ := pair_eq_zero_of_semilinear_swap σ s₁ s₃ c₃ c₁ hProdMin hMin
  obtain ⟨hs₂, hs₄⟩ := pair_eq_zero_of_semilinear_swap σ s₂ s₄ c₄ c₂ hProdMax hMax
  ext i j
  fin_cases i <;> fin_cases j <;> simp [differential, hs₁, hs₂, hs₃, hs₄]

/-- The full count criterion uses one ordinary matrix and its semilinear
symmetry at the same datum. -/
theorem zero_of_square_and_diagonal_gauge (σ : R ≃+* R)
    (s₁ s₂ s₃ s₄ : R) (g : Fin 4 → Rˣ)
    (hD : differential 0 0 s₁ s₂ s₃ s₄ * differential 0 0 s₁ s₂ s₃ s₄ = 0)
    (hGauge : differential 0 0 s₁ s₂ s₃ s₄ * Matrix.diagonal (fun i ↦ (g i : R)) =
      Matrix.diagonal (fun i ↦ (g i : R)) *
        swapMatrix σ (differential 0 0 s₁ s₂ s₃ s₄)) :
    differential 0 0 s₁ s₂ s₃ s₄ = 0 :=
  differential_eq_zero_of_semilinear_swap σ s₁ s₂ s₃ s₄ (g 1) (g 0) (g 3) (g 2) hD
    (scalar_swap_min_of_diagonal_gauge σ s₁ s₂ s₃ s₄ g hGauge)
    (scalar_swap_max_of_diagonal_gauge σ s₁ s₂ s₃ s₄ g hGauge)

end JainFirst.Pairwise.SemilinearVertexCancellation
