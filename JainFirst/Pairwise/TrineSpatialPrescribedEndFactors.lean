module

public import JainFirst.Native.StripAnalysis.StripCommonPlaneEndFactor
public import Mathlib.Algebra.Order.Floor.Ring
import all JainFirst.Native.StripAnalysis.StripCommonPlaneEndFactor
import all JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd

/-!
# Prescribed reference angles for the actual trine endpoint frames

Fix a factorization of one pair of endpoint frames. Every other pair
spanning the same ordered real planes has an oriented factorization with
those same angles, up to explicitly retained integral half-turns. The
reference angles are inputs and are not chosen again for the second pair.
-/

public noncomputable section

open Complex Matrix Matrix.UnitaryGroup TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "MatR" => Matrix (Fin 3) (Fin 3) ℝ
local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "O₃" => Matrix.unitaryGroup (Fin 3) ℝ

/-- Changing the frames of fixed ordered endpoint planes preserves a
prescribed angle family modulo coordinate half-turns. Both new real
factors have determinant one, regardless of the frame orientations. -/
theorem exists_trineSpatial_prescribedEnd_factors
    (Z₀ Z₁ W₀ W₁ : U₃)
    (hLower : (Z₀ : Mat).realImage = (W₀ : Mat).realImage)
    (hUpper : (Z₁ : Mat).realImage = (W₁ : Mat).realImage)
    (L K : O₃) (q : Fin 3 → ℝ)
    (hFactor : Z₀⁻¹ * Z₁ = stripOrthogonalComplexification L *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q i)) * stripOrthogonalComplexification K) :
    ∃ (L' K' : O₃) (m : Fin 3 → ℤ),
      (L' : MatR).det = 1 ∧ (K' : MatR).det = 1 ∧
      W₀⁻¹ * W₁ = stripOrthogonalComplexification L' *
        unitaryTorusHom _ (fun i ↦ Circle.exp (-(q i + Real.pi * (m i : ℝ)))) *
          stripOrthogonalComplexification K' := by
  obtain ⟨C₀, hC₀⟩ := exists_stripOrthogonal_frameComparison Z₀ W₀ hLower
  obtain ⟨C₁, hC₁⟩ := exists_stripOrthogonal_frameComparison Z₁ W₁ hUpper
  let L₀ := C₀⁻¹ * L
  let K₀ := K * C₁
  obtain ⟨S, d, hS, hd, hLS, _⟩ := exists_stripOrthogonal_det_correction L₀
  obtain ⟨T, f, hT, hf, _, hTK⟩ := exists_stripOrthogonal_det_correction K₀
  obtain ⟨a, hSa, ha⟩ := stripOrthogonal_diagonalUnit 2 S d hS hd
  obtain ⟨b, hTb, hb⟩ := stripOrthogonal_diagonalUnit 2 T f hT hf
  have hab (i : Fin 3) : (a i * b i) * (a i * b i) = 1 := by
    rw [mul_mul_mul_comm, ha i, hb i, one_mul]
  choose m hm using fun i : Fin 3 ↦ circle_eq_exp_neg_int_pi (a i * b i) (hab i)
  let D := unitaryTorusHom (Fin 3) (fun i ↦ Circle.exp (-q i))
  let D' := unitaryTorusHom (Fin 3)
    (fun i ↦ Circle.exp (-(q i + Real.pi * (m i : ℝ))))
  have hD' : stripOrthogonalComplexification S * D * stripOrthogonalComplexification T = D' := by
    rw [hSa, hTb, ← map_mul, ← map_mul]
    apply congrArg (unitaryTorusHom (Fin 3))
    funext i
    change a i * Circle.exp (-q i) * b i = Circle.exp (-(q i + Real.pi * (m i : ℝ)))
    rw [neg_add, Circle.exp_add, hm i]
    ac_rfl
  have hSS : stripOrthogonalComplexification S * stripOrthogonalComplexification S = 1 := by
    rw [hSa, ← map_mul, ← map_one (unitaryTorusHom (Fin 3))]
    exact congrArg (unitaryTorusHom (Fin 3)) (funext ha)
  have hTT : stripOrthogonalComplexification T * stripOrthogonalComplexification T = 1 := by
    rw [hTb, ← map_mul, ← map_one (unitaryTorusHom (Fin 3))]
    exact congrArg (unitaryTorusHom (Fin 3)) (funext hb)
  have hOriginal : W₀⁻¹ * W₁ =
      stripOrthogonalComplexification L₀ * D * stripOrthogonalComplexification K₀ := by
    rw [hC₀, hC₁, _root_.mul_inv_rev]
    simp only [L₀, K₀, map_mul, map_inv, mul_assoc]
    rw [← mul_assoc Z₀⁻¹ Z₁, hFactor]
    simp only [D, mul_assoc]
  refine ⟨L₀ * S, T * K₀, m, hLS, hTK, ?_⟩
  change W₀⁻¹ * W₁ = stripOrthogonalComplexification (L₀ * S) * D' *
    stripOrthogonalComplexification (T * K₀)
  rw [hOriginal, ← hD']
  simp only [map_mul, mul_assoc]
  rw [← mul_assoc (stripOrthogonalComplexification S) (stripOrthogonalComplexification S),
    hSS, one_mul, ← mul_assoc (stripOrthogonalComplexification T) (stripOrthogonalComplexification T),
    hTT, one_mul]

/-- The scalar modal count records the exact integer half-turn change. -/
theorem trineSpatial_floor_halfTurn (q : ℝ) (m : ℤ) :
    ⌊-(q + Real.pi * (m : ℝ)) / Real.pi⌋ = ⌊-q / Real.pi⌋ - m := by
  rw [show -(q + Real.pi * (m : ℝ)) / Real.pi = -q / Real.pi - (m : ℝ) by
    field_simp [Real.pi_ne_zero]
    ring, Int.floor_sub_intCast]

/-- Coordinate half-turns change the full endpoint modal difference by
the difference of the two integer sums. -/
theorem trineSpatial_modalCount_halfTurns
    (q : Bool → Fin 3 → ℝ) (m : Bool → Fin 3 → ℤ) :
    (∑ i, (⌊-(q false i + Real.pi * (m false i : ℝ)) / Real.pi⌋ -
      ⌊-(q true i + Real.pi * (m true i : ℝ)) / Real.pi⌋)) =
    (∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋)) -
      (∑ i, m false i) + ∑ i, m true i := by
  simp_rw [trineSpatial_floor_halfTurn]
  simp only [Finset.sum_sub_distrib]
  ring

end JainFirst.Pairwise.TrineAmbient
