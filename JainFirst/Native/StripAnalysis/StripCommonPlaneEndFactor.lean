module

public import JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
public import JainFirst.Native.StripAnalysis.StripCommonBoundaryFrames
import all JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
import Mathlib.Tactic.Group

/-!
# Common diagonal angles for the same transverse end planes

Two ordered pairs of unitary frames spanning the same transverse planes admit
oriented real factorizations with diagonal angles differing by integral
half-turns. The real frame comparisons may have either determinant. Their signs
are absorbed into the diagonal angles, without requiring coherent orientations
of the frames at the two ends of a strip.
-/

public noncomputable section

open Complex Matrix Matrix.UnitaryGroup TauCeti

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ

private theorem circle_eq_exp_neg_int_pi (a : Circle) (ha : a * a = 1) :
    ∃ k : ℤ, Circle.exp (-(Real.pi * (k : ℝ))) = a := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective a
  have hTwo : Circle.exp (2 * θ) = 1 := by
    rw [two_mul, Circle.exp_add, hθ, ha]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hTwo
  refine ⟨-k, ?_⟩
  have hAngle : -(Real.pi * ((-k : ℤ) : ℝ)) = θ := by
    push_cast
    linarith [hk]
  rw [hAngle, hθ]

/-- Equal endpoint planes give diagonal end angles which agree modulo integral
half-turns, while all real factors can still be chosen with determinant one. -/
theorem exists_commonPlane_oriented_end_factors {n : ℕ}
    (A₀ A₁ B₀ B₁ : U (n + 1))
    (hLower : (A₀ : Mat (n + 1)).realImage = (B₀ : Mat (n + 1)).realImage)
    (hUpper : (A₁ : Mat (n + 1)).realImage = (B₁ : Mat (n + 1)).realImage)
    (hTrans : Disjoint (realSubspace (Fin (n + 1)))
      (((A₀⁻¹ * A₁ : U (n + 1)) : Mat (n + 1))).realImage) :
    ∃ (L K L' K' : O (n + 1)) (q : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℤ),
      (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      (L' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      (K' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      A₀⁻¹ * A₁ = stripOrthogonalComplexification L *
        unitaryTorusHom _ (fun i ↦ Circle.exp (-q i)) * stripOrthogonalComplexification K ∧
      B₀⁻¹ * B₁ = stripOrthogonalComplexification L' *
        unitaryTorusHom _ (fun i ↦ Circle.exp (-(q i + Real.pi * (m i : ℝ)))) *
          stripOrthogonalComplexification K' := by
  obtain ⟨C₀, hC₀⟩ := exists_stripOrthogonal_frameComparison A₀ B₀ hLower
  obtain ⟨C₁, hC₁⟩ := exists_stripOrthogonal_frameComparison A₁ B₁ hUpper
  obtain ⟨L, K, q, hL, hK, hFactor⟩ :=
    exists_stripUnitaryEnd_oriented_factor (A₀⁻¹ * A₁) hTrans
  let L₀ := C₀⁻¹ * L
  let K₀ := K * C₁
  obtain ⟨S, d, hS, hd, hLS, _⟩ := exists_stripOrthogonal_det_correction L₀
  obtain ⟨T, f, hT, hf, _, hTK⟩ := exists_stripOrthogonal_det_correction K₀
  obtain ⟨a, hSa, ha⟩ := stripOrthogonal_diagonalUnit n S d hS hd
  obtain ⟨b, hTb, hb⟩ := stripOrthogonal_diagonalUnit n T f hT hf
  have hab (i : Fin (n + 1)) : (a i * b i) * (a i * b i) = 1 := by
    rw [mul_mul_mul_comm, ha i, hb i, one_mul]
  choose m hm using fun i : Fin (n + 1) ↦ circle_eq_exp_neg_int_pi (a i * b i) (hab i)
  let D := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-q i))
  let D' := unitaryTorusHom (Fin (n + 1))
    (fun i ↦ Circle.exp (-(q i + Real.pi * (m i : ℝ))))
  have hD' : stripOrthogonalComplexification S * D * stripOrthogonalComplexification T = D' := by
    rw [hSa, hTb, ← map_mul, ← map_mul]
    apply congrArg (unitaryTorusHom (Fin (n + 1)))
    funext i
    change a i * Circle.exp (-q i) * b i = Circle.exp (-(q i + Real.pi * (m i : ℝ)))
    rw [neg_add, Circle.exp_add, hm i]
    ac_rfl
  have hSS : stripOrthogonalComplexification S * stripOrthogonalComplexification S = 1 := by
    rw [hSa, ← map_mul, ← map_one (unitaryTorusHom (Fin (n + 1)))]
    exact congrArg (unitaryTorusHom (Fin (n + 1))) (funext ha)
  have hTT : stripOrthogonalComplexification T * stripOrthogonalComplexification T = 1 := by
    rw [hTb, ← map_mul, ← map_one (unitaryTorusHom (Fin (n + 1)))]
    exact congrArg (unitaryTorusHom (Fin (n + 1))) (funext hb)
  have hOriginal : B₀⁻¹ * B₁ =
      stripOrthogonalComplexification L₀ * D * stripOrthogonalComplexification K₀ := by
    rw [hC₀, hC₁, _root_.mul_inv_rev]
    simp only [L₀, K₀, map_mul, map_inv, mul_assoc]
    rw [← mul_assoc A₀⁻¹ A₁, hFactor]
    simp only [D, mul_assoc]
  refine ⟨L, K, L₀ * S, T * K₀, q, m, hL, hK, hLS, hTK, hFactor, ?_⟩
  change B₀⁻¹ * B₁ = stripOrthogonalComplexification (L₀ * S) * D' *
    stripOrthogonalComplexification (T * K₀)
  rw [hOriginal, ← hD']
  simp only [map_mul, mul_assoc]
  rw [← mul_assoc (stripOrthogonalComplexification S) (stripOrthogonalComplexification S),
    hSS, one_mul, ← mul_assoc (stripOrthogonalComplexification T) (stripOrthogonalComplexification T),
    hTT, one_mul]

end JainFirst.Native.StripAnalysis
