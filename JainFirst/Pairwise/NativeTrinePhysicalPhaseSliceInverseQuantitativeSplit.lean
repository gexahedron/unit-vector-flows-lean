module

public import JainFirst.StripGluingInverse

/-!
Quantitative phase-slice inversion from the two actual approximate
kernel directions and a seed right inverse. The only injectivity
input is the absence of a joint kernel, to be proved by the reverse
native cut estimates. Surjectivity is independent of that input.
-/

@[expose] public noncomputable section

open Function

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

variable {E Y H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Seed-Newton projection of the two patched directions into the
actual centre kernel, followed by a small correction of the phase
response matrix. The matrix is not assumed to be exactly the identity
at finite neck. -/
theorem exists_quantitative_physicalKernelLift (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (B : E →L[ℝ] H) (U : H →L[ℝ] E)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hSmall : ‖B.comp U - ContinuousLinearMap.id ℝ H‖ +
      ‖B‖ * (‖Q‖ * ‖D.comp U‖) ≤ 1 / 2) :
    ∃ V : H →L[ℝ] E, D.comp V = 0 ∧ B.comp V = ContinuousLinearMap.id ℝ H ∧
      ‖V‖ ≤ 2 * (‖U‖ + ‖Q‖ * ‖D.comp U‖) := by
  let U₀ := U - Q.comp (D.comp U)
  have hDU₀ : D.comp U₀ = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : D (Q (D (U z))) = D (U z) := DFunLike.congr_fun hQ (D (U z))
    change D (U z - Q (D (U z))) = 0
    rw [map_sub, hz, sub_self]
  have hRec : B.comp U₀ - ContinuousLinearMap.id ℝ H =
      (B.comp U - ContinuousLinearMap.id ℝ H) - B.comp (Q.comp (D.comp U)) := by
    change B.comp (U - Q.comp (D.comp U)) - ContinuousLinearMap.id ℝ H = _
    rw [ContinuousLinearMap.comp_sub]
    abel
  have hBErr : ‖B.comp (Q.comp (D.comp U))‖ ≤ ‖B‖ * (‖Q‖ * ‖D.comp U‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_nonneg B))
  have hHalf : ‖(B.comp U₀).comp (ContinuousLinearMap.id ℝ H) -
      ContinuousLinearMap.id ℝ H‖ ≤ 1 / 2 := by
    rw [ContinuousLinearMap.comp_id, hRec]
    calc
      _ ≤ ‖B.comp U - ContinuousLinearMap.id ℝ H‖ + ‖B.comp (Q.comp (D.comp U))‖ :=
        norm_sub_le (B.comp U - ContinuousLinearMap.id ℝ H) (B.comp (Q.comp (D.comp U)))
      _ ≤ ‖B.comp U - ContinuousLinearMap.id ℝ H‖ + ‖B‖ * (‖Q‖ * ‖D.comp U‖) :=
        add_le_add le_rfl hBErr
      _ ≤ _ := hSmall
  obtain ⟨R, hR, hRnorm⟩ :=
    JainFirst.StripGluing.exists_rightInverse_of_approx_half
      (B.comp U₀) (ContinuousLinearMap.id ℝ H) hHalf
  let V := U₀.comp R
  have hDU : D.comp V = 0 := by
    change (D.comp U₀).comp R = 0
    rw [hDU₀, ContinuousLinearMap.zero_comp]
  have hBU : B.comp V = ContinuousLinearMap.id ℝ H := hR
  have hU₀ : ‖U₀‖ ≤ ‖U‖ + ‖Q‖ * ‖D.comp U‖ := by
    calc
      _ ≤ ‖U‖ + ‖Q.comp (D.comp U)‖ := norm_sub_le U (Q.comp (D.comp U))
      _ ≤ _ := add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le Q (D.comp U))
  have hTwoN : (0 : ℝ) ≤ 2 := by norm_num
  have hId : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hR₂ : ‖R‖ ≤ 2 := hRnorm.trans
    ((mul_le_mul_of_nonneg_left hId hTwoN).trans_eq (mul_one _))
  refine ⟨V, hDU, hBU, ?_⟩
  calc
    ‖V‖ ≤ ‖U₀‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖U‖ + ‖Q‖ * ‖D.comp U‖) * 2 :=
      mul_le_mul hU₀ hR₂ (ContinuousLinearMap.opNorm_nonneg R) (by positivity)
    _ = _ := mul_comm _ _

omit [CompleteSpace H] in
/-- The kernel lift removes the physical phases from the seed right
inverse, keeping the very same centre derivative and target. -/
theorem exists_quantitative_rightInverse_into_physicalSlice
    (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (B : E →L[ℝ] H) (V : H →L[ℝ] E)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y) (hD : D.comp V = 0)
    (hB : B.comp V = ContinuousLinearMap.id ℝ H) :
    ∃ R : Y →L[ℝ] E, D.comp R = ContinuousLinearMap.id ℝ Y ∧ B.comp R = 0 ∧
      ‖R‖ ≤ (1 + ‖V‖ * ‖B‖) * ‖Q‖ := by
  let BQ : Y →L[ℝ] H := B.comp Q
  let VBQ : Y →L[ℝ] E := V.comp BQ
  let R : Y →L[ℝ] E := Q - VBQ
  refine ⟨R, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    have h₀ : D (Q y) = y := DFunLike.congr_fun hQ y
    have h₁ : D (V (B (Q y))) = 0 := DFunLike.congr_fun hD (B (Q y))
    change D (Q y - V (B (Q y))) = y
    rw [map_sub, h₀, h₁, sub_zero]
  · apply ContinuousLinearMap.ext
    intro y
    have h₀ : B (V (B (Q y))) = B (Q y) := DFunLike.congr_fun hB (B (Q y))
    change B (Q y - V (B (Q y))) = 0
    rw [map_sub, h₀, sub_self]
  · have hBQ : ‖BQ‖ ≤ ‖B‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le B Q
    have hVBQ : ‖VBQ‖ ≤ ‖V‖ * (‖B‖ * ‖Q‖) :=
      (ContinuousLinearMap.opNorm_comp_le V BQ).trans
        (mul_le_mul_of_nonneg_left hBQ (ContinuousLinearMap.opNorm_nonneg V))
    calc
      ‖R‖ ≤ ‖Q‖ + ‖VBQ‖ := norm_sub_le Q VBQ
      _ ≤ ‖Q‖ + ‖V‖ * (‖B‖ * ‖Q‖) := add_le_add le_rfl hVBQ
      _ = _ := by ring

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
