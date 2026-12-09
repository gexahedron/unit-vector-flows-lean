module

public import JainFirst.Pairwise.SemilinearVertexCancellation
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Finite vertex coefficients from the completed square identity

After reversal leaves the four cross-circle entries, each entry is one
Laurent monomial times its ordinary finite coefficient. The two diagonal
entries of the completed square already give the required zero products
over the original coefficient field. Thus the original semilinear
relations suffice: no automorphism of the series field, global endpoint
grading, specialization of infinite series, or second geometric boundary
identity is needed.
-/

public noncomputable section

namespace JainFirst.Pairwise.SemilinearVertexCancellation

open ReversalCancellation

set_option autoImplicit false

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The diagonal entries of the completed square and the original
field-valued swap relations annihilate all four finite coefficients.
The four monomial exponents are arbitrary. -/
theorem coefficients_eq_zero_of_laurent_square_and_swap
    (σ : K ≃+* K) (s₁ s₂ s₃ s₄ : K) (n₁ n₂ n₃ n₄ : ℤ)
    (c₁ c₂ c₃ c₄ : Kˣ)
    (hD : differential 0 0 (HahnSeries.single n₁ s₁) (HahnSeries.single n₂ s₂)
        (HahnSeries.single n₃ s₃) (HahnSeries.single n₄ s₄) *
      differential 0 0 (HahnSeries.single n₁ s₁) (HahnSeries.single n₂ s₂)
        (HahnSeries.single n₃ s₃) (HahnSeries.single n₄ s₄) = 0)
    (hMin : (c₃ : K) * s₃ = (c₁ : K) * σ s₁)
    (hMax : (c₄ : K) * s₄ = (c₂ : K) * σ s₂) :
    s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0 := by
  have hProdMin : s₁ * s₃ = 0 := by
    apply (HahnSeries.single_eq_zero_iff (a := n₁ + n₃)).mp
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) (HahnSeries ℤ K) ↦ A 3 3) hD
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ,
      HahnSeries.single_mul_single] using h
  have hProdMax : s₂ * s₄ = 0 := by
    apply (HahnSeries.single_eq_zero_iff (a := n₂ + n₄)).mp
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) (HahnSeries ℤ K) ↦ A 2 2) hD
    simpa [differential, Matrix.mul_apply, Fin.sum_univ_succ,
      HahnSeries.single_mul_single] using h
  obtain ⟨h₁, h₃⟩ := pair_eq_zero_of_semilinear_swap σ s₁ s₃ c₃ c₁ hProdMin hMin
  obtain ⟨h₂, h₄⟩ := pair_eq_zero_of_semilinear_swap σ s₂ s₄ c₄ c₂ hProdMax hMax
  exact ⟨h₁, h₂, h₃, h₄⟩

end JainFirst.Pairwise.SemilinearVertexCancellation
