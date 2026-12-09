module

public import JainFirst.PolygonMaslovParity
public import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# Oriented boundary frames give even Maslov index (Lemma 5 of C3, generic core)

`maslovIndex_even_of_real_positive_return`: if a totally real loop is carried by a continuous
complex frame `A t` from a maximal totally real `L₀`, and the end frame is the start frame composed
with a complex-linear map `P` preserving `L₀` whose REAL determinant on `L₀` is positive (the frame
returns to the same ORIENTATION of `Λ 0 = Λ 1`), then the Maslov index is even. The real
determinant is converted to the complex one by Tau Ceti's
`IsMaximalTotallyReal.det_eq_det_restrict`, and the conclusion is
`PolygonFredholm.maslovIndex_even_of_positive_frame_transition`.

`maslovIndex_mod_two_eq_zero_of_real_positive_return` is the `ZMod 2` form consumed by the capping
arithmetic (`fixedIndex_parity_of_capping` takes `Even μ`).
-/

public noncomputable section

open TauCeti
open scoped unitInterval

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Capping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Lemma 5, generic core: an orientation-preserving return of a real frame gives even
Maslov index.** -/
theorem maslovIndex_even_of_real_positive_return (Λ : TotallyRealLoop E) {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (A : I → E ≃L[ℂ] E) (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (P : E →ₗ[ℂ] E) (hP : ∀ x ∈ L₀, P x ∈ L₀)
    (hdet : 0 < LinearMap.det ((P.restrictScalars ℝ).restrict hP))
    (hret : ((A 1).toLinearEquiv : E →ₗ[ℂ] E) = ((A 0).toLinearEquiv : E →ₗ[ℂ] E) ∘ₗ P) :
    Even Λ.maslovIndex := by
  refine PolygonFredholm.maslovIndex_even_of_positive_frame_transition Λ A hA hplanes hdet ?_
  rw [hret, LinearMap.det_comp, hL₀.det_eq_det_restrict P hP, mul_comm]

/-- The `ZMod 2` form. -/
theorem maslovIndex_mod_two_eq_zero_of_real_positive_return (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (A : I → E ≃L[ℂ] E) (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (P : E →ₗ[ℂ] E) (hP : ∀ x ∈ L₀, P x ∈ L₀)
    (hdet : 0 < LinearMap.det ((P.restrictScalars ℝ).restrict hP))
    (hret : ((A 1).toLinearEquiv : E →ₗ[ℂ] E) = ((A 0).toLinearEquiv : E →ₗ[ℂ] E) ∘ₗ P) :
    (Λ.maslovIndex : ZMod 2) = 0 := by
  obtain ⟨k, hk⟩ := maslovIndex_even_of_real_positive_return Λ hL₀ A hA hplanes P hP hdet hret
  rw [hk, Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]

end JainFirst.Unconditional.Polygon.Capping
