module

public import JainFirst.Pairwise.SemilinearVertexCancellation

/-!
# One diagonal boundary identity suffices for the four-generator count

The original order in `ReversalCancellation.differential` is
`(M₊, m₊, M₋, m₋)`, with columns as inputs. After the same-circle
entries vanish, the `(0,0)` entry of the square is `s₄ * s₂`.
The factor swap relates `s₄` to `s₂` semilinearly. Antipodal reversal
relates `s₃` to `s₂` and `s₁` to `s₄`, each up to its original endpoint
unit. Therefore one scalar boundary identity kills all four entries.

The theorem does not assume the full matrix square is zero. Its scalar
boundary identity and the two cross-fibre reversal comparisons remain
explicit inputs; this module constructs no geometric compactification.
-/

@[expose] public section

namespace JainFirst.Pairwise.SemilinearVertexCancellation

open ReversalCancellation

variable {R : Type*} [CommRing R] [IsDomain R]

/-- One zero product, the maximum-pair swap and the two actual reversal
unit relations annihilate all four cross-circle coefficients. -/
theorem coefficients_eq_zero_of_one_product_swap_and_reversal
    (σ : R ≃+* R) (s₁ s₂ s₃ s₄ : R) (b c d : Rˣ)
    (hProduct : s₂ * s₄ = 0)
    (hSwap : s₄ = (b : R) * σ s₂)
    (hReversalThree : s₃ = (c : R) * s₂)
    (hReversalOne : s₁ = (d : R) * s₄) :
    s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0 := by
  obtain ⟨h₂, h₄⟩ := pair_eq_zero_of_semilinear_swap σ s₂ s₄ 1 b hProduct
    (by simpa using hSwap)
  have h₃ : s₃ = 0 := by simpa [h₂] using hReversalThree
  have h₁ : s₁ = 0 := by simpa [h₄] using hReversalOne
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- In the original four-generator order, only the maximum-positive
diagonal entry of the squared count is required. -/
theorem coefficients_eq_zero_of_one_diagonal_swap_and_reversal
    (σ : R ≃+* R) (s₁ s₂ s₃ s₄ : R) (b c d : Rˣ)
    (hDiagonal :
      (differential 0 0 s₁ s₂ s₃ s₄ * differential 0 0 s₁ s₂ s₃ s₄) 0 0 = 0)
    (hSwap : s₄ = (b : R) * σ s₂)
    (hReversalThree : s₃ = (c : R) * s₂)
    (hReversalOne : s₁ = (d : R) * s₄) :
    s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0 := by
  have hProduct : s₂ * s₄ = 0 := by
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm] using hDiagonal
  exact coefficients_eq_zero_of_one_product_swap_and_reversal
    σ s₁ s₂ s₃ s₄ b c d hProduct hSwap hReversalThree hReversalOne

/-- The complete original four-generator count vanishes from the single
diagonal boundary identity and the three stated symmetry comparisons. -/
theorem differential_eq_zero_of_one_diagonal_swap_and_reversal
    (σ : R ≃+* R) (s₁ s₂ s₃ s₄ : R) (b c d : Rˣ)
    (hDiagonal :
      (differential 0 0 s₁ s₂ s₃ s₄ * differential 0 0 s₁ s₂ s₃ s₄) 0 0 = 0)
    (hSwap : s₄ = (b : R) * σ s₂)
    (hReversalThree : s₃ = (c : R) * s₂)
    (hReversalOne : s₁ = (d : R) * s₄) :
    differential 0 0 s₁ s₂ s₃ s₄ = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := coefficients_eq_zero_of_one_diagonal_swap_and_reversal
    σ s₁ s₂ s₃ s₄ b c d hDiagonal hSwap hReversalThree hReversalOne
  ext i j
  fin_cases i <;> fin_cases j <;> simp [differential, h₁, h₂, h₃, h₄]

end JainFirst.Pairwise.SemilinearVertexCancellation
