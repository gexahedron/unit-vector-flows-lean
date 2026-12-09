module

public import JainFirst.PolygonMaslovParity
public import JainFirst.PolygonFredholmCapping
import all JainFirst.PolygonFredholmCapping
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Honest Maslov parity from the endpoint determinant frames

The normalized determinant of a frame changes by `(-1)^μ` around a totally real
loop. Its closure is therefore equivalent to even Maslov index. An orientation
reversing return contributes one to the mod-two index; positivity of the corner
rotations supplies no automatic evenness.

The final formula retains this contribution in the polygon capping index. It
applies to transverse intersection corners and to chord caps alike, and does not
identify an arbitrarily prescribed generator grading with a geometric one.
-/

public noncomputable section

open Module TauCeti
open scoped unitInterval ENNReal NNReal Classical

namespace JainFirst.CornerCap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Parity detected by the endpoint normalized determinants of a complex frame. -/
def frameParity (A : I → E ≃L[ℂ] E) : ZMod 2 :=
  if (A 0).normalizedDet = (A 1).normalizedDet then 0 else 1

/-- The normalized determinant changes by exactly `(-1)^μ` along a framed boundary loop. -/
theorem normalizedDet_endpoint (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    ((A 1).normalizedDet : ℂ) =
      (-1 : ℂ) ^ Λ.maslovIndex * ((A 0).normalizedDet : ℂ) := by
  let δ : Path (A 0).normalizedDet (A 1).normalizedDet :=
    { toFun := fun t ↦ (A t).normalizedDet
      continuous_toFun := hA.normalizedDet
      source' := rfl
      target' := rfl }
  obtain ⟨φ, hφ⟩ := Circle.exists_lift δ
  have hangle (t : I) : Complex.exp ((φ t : ℂ) * Complex.I) =
      ((A t).normalizedDet : ℂ) := congrArg Subtype.val (hφ t)
  have hdet (t : I) : LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E) =
      ‖LinearMap.det ((A t).toLinearEquiv : E →ₗ[ℂ] E)‖ *
        Complex.exp ((φ t : ℂ) * Complex.I) := by
    rw [hangle]
    exact (A t).det_eq_norm_mul_normalizedDet
  have hμ := Λ.sub_eq_maslovIndex_mul_pi
    (fun t ↦ (A t).toLinearEquiv) hplanes φ.continuous hdet
  have hdiff : (φ 1 : ℂ) * Complex.I - (φ 0 : ℂ) * Complex.I =
      (Λ.maslovIndex : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    rw [← sub_mul, ← Complex.ofReal_sub, hμ, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  have hsign : (-1 : ℂ) ^ Λ.maslovIndex =
      ((A 1).normalizedDet : ℂ) / ((A 0).normalizedDet : ℂ) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← hdiff,
      Complex.exp_sub, hangle, hangle]
  exact ((eq_div_iff (A 0).normalizedDet.coe_ne_zero).1 hsign).symm

/-- Evenness is equivalent to closure of the normalized determinant, for every frame. -/
theorem maslovIndex_even_iff_normalizedDet (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    Even Λ.maslovIndex ↔ (A 0).normalizedDet = (A 1).normalizedDet := by
  constructor
  · intro h
    apply Circle.ext
    rw [normalizedDet_endpoint Λ A hA hplanes, h.neg_one_zpow, one_mul]
  · exact PolygonFredholm.maslovIndex_even_of_normalized_frame Λ A hA hplanes

/-- The mod-two Maslov index is computed by the actual endpoint determinant frames. -/
theorem maslovIndex_mod_two_eq_frameParity (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hplanes : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    (Λ.maslovIndex : ZMod 2) = frameParity A := by
  by_cases h : Even Λ.maslovIndex
  · obtain ⟨k, hk⟩ := h
    have hc := (maslovIndex_even_iff_normalizedDet Λ A hA hplanes).1 ⟨k, hk⟩
    simp only [frameParity, hc, ite_true]
    rw [hk, Int.cast_add, ← two_mul]
    rw [show (2 : ZMod 2) = 0 from by decide, zero_mul]
  · have hc := mt (maslovIndex_even_iff_normalizedDet Λ A hA hplanes).2 h
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 h
    simp only [frameParity, hc, ite_false]
    rw [hk]
    push_cast
    rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, zero_add]

/-- Geometric Maslov parity does not depend on the chosen continuous frame. -/
theorem frameParity_eq (Λ : TotallyRealLoop E)
    {L₀ L₁ : Submodule ℝ E} (A B : I → E ≃L[ℂ] E)
    (hA : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hB : Continuous fun t ↦ (B t : E →L[ℂ] E))
    (hplanesA : ∀ t, Λ t = L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hplanesB : ∀ t, Λ t = L₁.map ((B t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    frameParity A = frameParity B :=
  (maslovIndex_mod_two_eq_frameParity Λ A hA hplanesA).symm.trans
    (maslovIndex_mod_two_eq_frameParity Λ B hB hplanesB)

end JainFirst.CornerCap

namespace JainFirst.PolygonFredholm

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  {hp : 2 < p} {m : ℕ} {B F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The full polygon parity includes the computed determinant return contribution.
It is removed precisely when the normalized determinant closes. -/
theorem CappingData.index_mod_two_of_frame (C : CappingData hp m B F)
    (D : B →L[ℝ] F) (hC : C.CompactComparison) (hD : C.RealizesLinearization D)
    {L₀ : Submodule ℝ (Fin C.rank → ℂ)}
    (A : I → (Fin C.rank → ℂ) ≃L[ℂ] (Fin C.rank → ℂ))
    (hA : Continuous fun t ↦ (A t : (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ)))
    (hplanes : ∀ t, C.boundaryLoop t =
      L₀.map ((A t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    D.IsFredholm ∧ (D.index : ZMod 2) =
      C.rank + CornerCap.frameParity A - (C.capOperator.index : ZMod 2) + m := by
  obtain ⟨hfred, hi⟩ := C.isFredholm_index D hC hD
  refine ⟨hfred, ?_⟩
  rw [hi]
  simp only [CappingData.viterboIndex]
  push_cast
  rw [CornerCap.maslovIndex_mod_two_eq_frameParity C.boundaryLoop A hA hplanes]

end JainFirst.PolygonFredholm
