module

public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Map
public import Mathlib.Data.ZMod.Basic

/-!
# Parity of framed totally real boundary loops

The Maslov phase is the square of the normalized determinant of a complex frame.
Consequently a frame whose normalized determinant closes gives an even Maslov index.
The frame itself need not close. This is the parity input needed when capping oriented
Lagrangian boundary conditions. Constructing that frame for an actual polygon remains
a separate geometric task.
-/

public noncomputable section

open TauCeti
open scoped ComplexConjugate unitInterval

namespace JainFirst.PolygonFredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous frame with closed normalized determinant has even Maslov index.
Only the determinant phase has to close; equality of the endpoint frames is unnecessary. -/
theorem maslovIndex_even_of_normalized_frame (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hdet : (A 0).normalizedDet = (A 1).normalizedDet) : Even Λ.maslovIndex := by
  have hL₀ := (Λ.isMaximalTotallyReal 0).of_map_linearEquiv
    (A 0).toLinearEquiv (hplanes 0)
  let δ : Path (A 0).normalizedDet (A 0).normalizedDet :=
    { toFun := fun t ↦ (A t).normalizedDet
      continuous_toFun := hA.normalizedDet
      source' := rfl
      target' := hdet.symm }
  have hδ (t : I) : LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E) =
      ‖LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E)‖ * (δ t : ℂ) :=
    (A t).det_eq_norm_mul_normalizedDet
  have hphase (t : I) :
      ((δ.mul δ) t : ℂ) = hL₀.maslovPhase (Λ.isMaximalTotallyReal t) := by
    rw [Path.mul_apply, Circle.coe_mul,
      hL₀.maslovPhase_congr (Λ.isMaximalTotallyReal t)
        (hL₀.map_linearEquiv (A t).toLinearEquiv) (hplanes t),
      IsMaximalTotallyReal.maslovPhase_map]
    have hn : ((‖LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E)‖ : ℝ) : ℂ) ≠ 0 := by
      simpa only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero] using
        (A t).toLinearEquiv.isUnit_det'.ne_zero
    rw [hδ t]
    simp [← Circle.coe_inv_eq_conj, mul_div_mul_left _ _ hn]
  exact ⟨Circle.degree δ, by
    rw [Λ.maslovIndex_eq_degree hL₀ (δ.mul δ) hphase, Circle.degree_mul]⟩

/-- The capping parity form of `maslovIndex_even_of_normalized_frame`. -/
theorem maslovIndex_mod_two_of_normalized_frame (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hdet : (A 0).normalizedDet = (A 1).normalizedDet) :
    (Λ.maslovIndex : ZMod 2) = 0 := by
  obtain ⟨k, hk⟩ := maslovIndex_even_of_normalized_frame Λ A hA hplanes hdet
  rw [hk, Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]

/-- A closed frame is sufficient for the evenness of the boundary Maslov index. -/
theorem maslovIndex_even_of_closed_frame (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hclosed : A 0 = A 1) : Even Λ.maslovIndex :=
  maslovIndex_even_of_normalized_frame Λ A hA hplanes (congrArg (·.normalizedDet) hclosed)

/-- Positive real determinant transition is the orientation condition needed for
even Maslov index. The endpoint frames may differ by any such transition. -/
theorem maslovIndex_even_of_positive_frame_transition (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    {r : ℝ} (hr : 0 < r)
    (htransition : LinearMap.det ((A 1).toLinearEquiv : E →ₗ[ℂ] E) =
      (r : ℂ) * LinearMap.det ((A 0).toLinearEquiv : E →ₗ[ℂ] E)) :
    Even Λ.maslovIndex := by
  apply maslovIndex_even_of_normalized_frame Λ A hA hplanes
  apply Circle.ext
  rw [ContinuousLinearEquiv.coe_normalizedDet, ContinuousLinearEquiv.coe_normalizedDet,
    htransition, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- Changing the frame by any closed complex gauge preserves Maslov parity, even
when that gauge does not extend over the disc. -/
theorem maslovIndex_mod_two_map (Λ : TotallyRealLoop E) (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E)) (hclosed : A 0 = A 1) :
    ((Λ.map A hA hclosed).maslovIndex : ZMod 2) = (Λ.maslovIndex : ZMod 2) := by
  let δ : Path (A 0).normalizedDet (A 0).normalizedDet :=
    { toFun := fun t ↦ (A t).normalizedDet
      continuous_toFun := hA.normalizedDet
      source' := rfl
      target' := by rw [hclosed] }
  rw [Λ.maslovIndex_map A hA hclosed δ (fun t ↦ (A t).det_eq_norm_mul_normalizedDet)]
  push_cast
  rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, add_zero]

end JainFirst.PolygonFredholm
