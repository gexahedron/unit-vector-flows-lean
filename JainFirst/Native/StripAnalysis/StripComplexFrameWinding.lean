module

public import JainFirst.Native.StripAnalysis.StripDeterminantGaugeSquare
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Map
public import JainFirst.DeterminantSquareSection
import all JainFirst.Native.StripAnalysis.StripDeterminantGaugeSquare

/-!
# Relative determinant winding for complex boundary frames

The squared normalized determinant depends only on the real plane spanned by
a complex frame. Changes of ambient frame over the two compactified squares
therefore preserve the relative winding when they agree at the common ends.
The changes of frame need not be unitary.
-/

@[expose] public noncomputable section

open TauCeti
open scoped ComplexConjugate unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The phase of the squared determinant of an actual complex frame. -/
def complexFrameSquaredPhase (A : V ≃L[ℂ] V) : Circle := A.normalizedDet ^ 2

theorem coe_complexFrameSquaredPhase (A : V ≃L[ℂ] V) :
    (complexFrameSquaredPhase A : ℂ) =
      LinearMap.det (A.toLinearEquiv : V →ₗ[ℂ] V) /
        conj (LinearMap.det (A.toLinearEquiv : V →ₗ[ℂ] V)) := by
  have hn : (‖LinearMap.det (A.toLinearEquiv : V →ₗ[ℂ] V)‖ : ℂ) ≠ 0 := by
    simpa only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero] using A.toLinearEquiv.isUnit_det'.ne_zero
  change ((A.normalizedDet : Circle) : ℂ) ^ 2 = _
  conv_rhs => rw [A.det_eq_norm_mul_normalizedDet]
  simp only [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
    mul_div_mul_left _ _ hn, div_eq_mul_inv, ← Circle.coe_inv, inv_inv, pow_two]

/-- Two complex frames spanning the same real form have the same squared
determinant phase, regardless of the orientation of their real bases. -/
theorem complexFrameSquaredPhase_eq_of_plane {L : Submodule ℝ V}
    (hL : IsComplexRealForm L) (A B : V ≃L[ℂ] V)
    (h : L.map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map (B.toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    complexFrameSquaredPhase A = complexFrameSquaredPhase B := by
  apply Circle.ext
  rw [coe_complexFrameSquaredPhase, coe_complexFrameSquaredPhase,
    ← hL.maslovPhase_map A.toLinearEquiv, ← hL.maslovPhase_map B.toLinearEquiv]
  exact hL.maslovPhase_congr (hL.map_linearEquiv A.toLinearEquiv)
    (hL.map_linearEquiv B.toLinearEquiv) h

@[simp]
theorem complexFrameSquaredPhase_trans (A B : V ≃L[ℂ] V) :
    complexFrameSquaredPhase (A.trans B) = complexFrameSquaredPhase A * complexFrameSquaredPhase B := by
  simp only [complexFrameSquaredPhase, ContinuousLinearEquiv.normalizedDet_trans, mul_pow]

/-- The actual plane spanned by a composite frame is the image of its original
plane under the change of ambient frame. -/
theorem complexFramePlane_trans (L : Submodule ℝ V) (A B : V ≃L[ℂ] V) :
    L.map ((A.trans B).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (L.map (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
        (B.toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
  change L.map ((B.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
    (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)) = _
  exact Submodule.map_comp (A.toLinearEquiv.toLinearMap.restrictScalars ℝ)
    (B.toLinearEquiv.toLinearMap.restrictScalars ℝ) L

/-- The four signed boundary phases of two frames on compactified strips. -/
def relativeComplexFramePhase (A B : Bool → I → V ≃L[ℂ] V) (s : I) : Circle :=
  complexFrameSquaredPhase (A false s) * (complexFrameSquaredPhase (A true s))⁻¹ *
    (complexFrameSquaredPhase (B false s))⁻¹ * complexFrameSquaredPhase (B true s)

theorem continuous_relativeComplexFramePhase (A B : Bool → I → V ≃L[ℂ] V)
    (hA : ∀ b, Continuous fun s ↦ (A b s : V →L[ℂ] V))
    (hB : ∀ b, Continuous fun s ↦ (B b s : V →L[ℂ] V)) :
    Continuous (relativeComplexFramePhase A B) := by
  exact ((((hA false).normalizedDet.pow 2).mul ((hA true).normalizedDet.pow 2).inv).mul
    ((hB false).normalizedDet.pow 2).inv).mul ((hB true).normalizedDet.pow 2)

theorem relativeComplexFramePhase_eq_one {L : Submodule ℝ V} (hL : IsComplexRealForm L)
    (A B : Bool → I → V ≃L[ℂ] V) (s : I)
    (h : ∀ b, L.map ((A b s).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map ((B b s).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    relativeComplexFramePhase A B s = 1 := by
  have hp (b : Bool) := complexFrameSquaredPhase_eq_of_plane hL (A b s) (B b s) (h b)
  simp only [relativeComplexFramePhase, hp]
  simp [mul_comm, mul_left_comm]

/-- The relative loop determined by actual complex boundary frames with common
end planes. Its value is the signed product of their squared determinants. -/
def relativeComplexFrameLoop {L : Submodule ℝ V} (hL : IsComplexRealForm L)
    (A B : Bool → I → V ≃L[ℂ] V)
    (hA : ∀ b, Continuous fun s ↦ (A b s : V →L[ℂ] V))
    (hB : ∀ b, Continuous fun s ↦ (B b s : V →L[ℂ] V))
    (hLeft : ∀ b, L.map ((A b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map ((B b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hRight : ∀ b, L.map ((A b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map ((B b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ)) : Path (1 : Circle) 1 where
  toFun := relativeComplexFramePhase A B
  continuous_toFun := continuous_relativeComplexFramePhase A B hA hB
  source' := relativeComplexFramePhase_eq_one hL A B 0 hLeft
  target' := relativeComplexFramePhase_eq_one hL A B 1 hRight

/-- Applying actual changes of ambient complex frame multiplies the relative
phase by their four-edge determinant quotient. -/
theorem relativeComplexFramePhase_map_square
    (A B : Bool → I → V ≃L[ℂ] V) (G H : I × I → V ≃L[ℂ] V) (s : I) :
    relativeComplexFramePhase
        (fun b t ↦ (A b t).trans (G (t, if b then 1 else 0)))
        (fun b t ↦ (B b t).trans (H (t, if b then 1 else 0))) s =
      relativeComplexFramePhase A B s *
        relativeSquareBoundaryPhase (fun q ↦ complexFrameSquaredPhase (G q))
          (fun q ↦ complexFrameSquaredPhase (H q)) 1 s := by
  simp only [relativeComplexFramePhase, complexFrameSquaredPhase_trans,
    relativeSquareBoundaryPhase, Bool.false_eq_true, ↓reduceIte, _root_.mul_inv_rev]
  ac_rfl

/-- The full integer winding is unchanged by compatible changes of actual
ambient complex frame over the two compactified strips. -/
theorem degree_relativeComplexFrameLoop_map_square
    {L : Submodule ℝ V} (hL : IsComplexRealForm L)
    (A B : Bool → I → V ≃L[ℂ] V)
    (hA : ∀ b, Continuous fun s ↦ (A b s : V →L[ℂ] V))
    (hB : ∀ b, Continuous fun s ↦ (B b s : V →L[ℂ] V))
    (hLeft : ∀ b, L.map ((A b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map ((B b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (hRight : ∀ b, L.map ((A b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map ((B b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ))
    (G H : I × I → V ≃L[ℂ] V)
    (hG : Continuous fun q ↦ (G q : V →L[ℂ] V))
    (hH : Continuous fun q ↦ (H q : V →L[ℂ] V))
    (hGL : ∀ t, G (0, t) = H (0, t)) (hGR : ∀ t, G (1, t) = H (1, t)) :
    ∃ (hA' : ∀ b, Continuous fun s ↦
        ((A b s).trans (G (s, if b then 1 else 0)) : V →L[ℂ] V))
      (hB' : ∀ b, Continuous fun s ↦
        ((B b s).trans (H (s, if b then 1 else 0)) : V →L[ℂ] V))
      (hLeft' : ∀ b,
        L.map (((A b 0).trans (G (0, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        L.map (((B b 0).trans (H (0, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ))
      (hRight' : ∀ b,
        L.map (((A b 1).trans (G (1, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        L.map (((B b 1).trans (H (1, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ)),
      Circle.degree (relativeComplexFrameLoop hL
        (fun b t ↦ (A b t).trans (G (t, if b then 1 else 0)))
        (fun b t ↦ (B b t).trans (H (t, if b then 1 else 0))) hA' hB' hLeft' hRight') =
      Circle.degree (relativeComplexFrameLoop hL A B hA hB hLeft hRight) := by
  have hA' (b : Bool) : Continuous fun s ↦
      ((A b s).trans (G (s, if b then 1 else 0)) : V →L[ℂ] V) :=
    (hG.comp (continuous_id.prodMk continuous_const)).clm_comp (hA b)
  have hB' (b : Bool) : Continuous fun s ↦
      ((B b s).trans (H (s, if b then 1 else 0)) : V →L[ℂ] V) :=
    (hH.comp (continuous_id.prodMk continuous_const)).clm_comp (hB b)
  have hLeft' (b : Bool) :
      L.map (((A b 0).trans (G (0, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map (((B b 0).trans (H (0, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
    rw [complexFramePlane_trans, complexFramePlane_trans, hLeft b, hGL]
  have hRight' (b : Bool) :
      L.map (((A b 1).trans (G (1, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      L.map (((B b 1).trans (H (1, if b then 1 else 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
    rw [complexFramePlane_trans, complexFramePlane_trans, hRight b, hGR]
  refine ⟨hA', hB', hLeft', hRight', ?_⟩
  apply degree_eq_of_relative_square_gauge
    (relativeComplexFrameLoop hL A B hA hB hLeft hRight) _
    (fun q ↦ complexFrameSquaredPhase (G q)) (fun q ↦ complexFrameSquaredPhase (H q))
    (hG.normalizedDet.pow 2) (hH.normalizedDet.pow 2)
    (fun t ↦ congrArg complexFrameSquaredPhase (hGL t))
    (fun t ↦ congrArg complexFrameSquaredPhase (hGR t))
  exact relativeComplexFramePhase_map_square A B G H

end JainFirst.Native.StripAnalysis
