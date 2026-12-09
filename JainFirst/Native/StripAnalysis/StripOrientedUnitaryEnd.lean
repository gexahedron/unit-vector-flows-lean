module

public import JainFirst.Native.StripAnalysis.StripUnitaryEndFactor

/-! Diagonal end coordinates with both real comparisons orientation preserving. -/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Metric Set TauCeti

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

private theorem stripOrthogonal_diagonalUnit (n : ℕ)
    (S : unitaryGroup (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ)
    (hS : (S : Matrix _ _ ℝ) = diagonal d) (hd : ∀ i, d i ^ 2 = 1) :
    ∃ a : Fin (n + 1) → Circle,
      stripOrthogonalComplexification S = unitaryTorusHom _ a ∧ ∀ i, a i * a i = 1 := by
  have hCases (i : Fin (n + 1)) : d i = 1 ∨ d i = -1 := by
    have h : (d i - 1) * (d i + 1) = 0 := by nlinarith only [hd i]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linarith only [h])
  let a (i : Fin (n + 1)) : Circle :=
    ⟨(d i : ℂ), mem_sphere_zero_iff_norm.mpr (by rcases hCases i with h | h <;> simp [h])⟩
  refine ⟨a, Subtype.ext ?_, fun i ↦ Circle.ext ?_⟩
  · rw [stripOrthogonalComplexification_matrix, hS, Matrix.diagonal_map Complex.ofReal_zero,
      coe_unitaryTorusHom]
  · change (d i : ℂ) * (d i : ℂ) = (1 : ℂ)
    rcases hCases i with h | h <;> simp [h]

/-- The real ends of the factorization can both have positive determinant.
One diagonal angle absorbs the possible upper orientation sign. -/
theorem exists_stripUnitaryEnd_oriented_factor {n : ℕ}
    (U : unitaryGroup (Fin (n + 1)) ℂ)
    (hTrans : Disjoint (realSubspace (Fin (n + 1)))
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).realImage) :
    ∃ (L R : unitaryGroup (Fin (n + 1)) ℝ) (θ : Fin (n + 1) → ℝ),
      (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 ∧
      U = stripOrthogonalComplexification L *
        unitaryTorusHom _ (fun i ↦ Circle.exp (-θ i)) * stripOrthogonalComplexification R := by
  obtain ⟨A, B, q, hU⟩ := exists_stripUnitaryEnd_factor U hTrans
  obtain ⟨S, d, hSd, hd, hAL, _⟩ := exists_stripOrthogonal_det_correction A
  obtain ⟨a, hS, ha⟩ := stripOrthogonal_diagonalUnit n S d hSd hd
  let D := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-q i))
  have hSDS : stripOrthogonalComplexification S * D * stripOrthogonalComplexification S = D := by
    rw [hS, ← map_mul, ← map_mul]
    congr 1
    funext i
    change a i * Circle.exp (-q i) * a i = Circle.exp (-q i)
    rw [mul_comm (a i) (Circle.exp (-q i)), mul_assoc, ha i, mul_one]
  let L := A * S
  let B' := S * B
  have hU' : U = stripOrthogonalComplexification L * D * stripOrthogonalComplexification B' := by
    calc
      U = stripOrthogonalComplexification A * D * stripOrthogonalComplexification B := hU
      _ = stripOrthogonalComplexification A *
          (stripOrthogonalComplexification S * D * stripOrthogonalComplexification S) *
          stripOrthogonalComplexification B := by rw [hSDS]
      _ = _ := by simp only [L, B', map_mul, mul_assoc]
  obtain ⟨T, f, hTf, hf, _, hBR⟩ := exists_stripOrthogonal_det_correction B'
  obtain ⟨b, hT, hb⟩ := stripOrthogonal_diagonalUnit n T f hTf hf
  choose q' hq' using (fun i : Fin (n + 1) ↦ Circle.exp_surjective (Circle.exp (-q i) * b i))
  let R := T * B'
  let D' := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-(-q' i)))
  have hD' : D' = D * stripOrthogonalComplexification T := by
    rw [hT, ← map_mul]
    unfold D'
    apply congrArg (unitaryTorusHom (Fin (n + 1)))
    funext i
    change Circle.exp (-(-q' i)) = Circle.exp (-q i) * b i
    rw [neg_neg, hq' i]
  have hTT : stripOrthogonalComplexification T * stripOrthogonalComplexification T = 1 := by
    rw [hT, ← map_mul, ← map_one (unitaryTorusHom (Fin (n + 1)))]
    congr 1
    exact funext hb
  refine ⟨L, R, -q', hAL, hBR, ?_⟩
  change U = stripOrthogonalComplexification L * D' * stripOrthogonalComplexification R
  rw [hU', hD']
  simp only [R, map_mul, mul_assoc]
  rw [← mul_assoc (stripOrthogonalComplexification T) (stripOrthogonalComplexification T), hTT, one_mul]

end JainFirst.Native.StripAnalysis

