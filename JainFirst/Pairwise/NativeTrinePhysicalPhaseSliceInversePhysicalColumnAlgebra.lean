module

public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Ring

/-! Norm estimates for the actual two translation columns used in the
original physical phase chart. -/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false

local notation "Point" => ℝ × ℝ

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pair of columns with respect to the original two scalar phase values. -/
def physicalTwoColumns (v₀ v₁ : X) : Point →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v₀ +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₁

theorem norm_physicalTwoColumns_le (v₀ v₁ : X) :
    ‖physicalTwoColumns v₀ v₁‖ ≤ ‖v₀‖ + ‖v₁‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  change ‖x.1 • v₀ + x.2 • v₁‖ ≤ _
  calc
    _ ≤ ‖x.1‖ * ‖v₀‖ + ‖x.2‖ * ‖v₁‖ := by
      simpa only [norm_smul] using norm_add_le (x.1 • v₀) (x.2 • v₁)
    _ ≤ ‖x‖ * ‖v₀‖ + ‖x‖ * ‖v₁‖ := add_le_add
      (mul_le_mul_of_nonneg_right (norm_fst_le x) (norm_nonneg v₀))
      (mul_le_mul_of_nonneg_right (norm_snd_le x) (norm_nonneg v₁))
    _ = _ := by ring

theorem norm_comp_physicalTwoColumns_le (D : X →L[ℝ] Y) (v₀ v₁ : X) :
    ‖D.comp (physicalTwoColumns v₀ v₁)‖ ≤ ‖D v₀‖ + ‖D v₁‖ := by
  have he : D.comp (physicalTwoColumns v₀ v₁) = physicalTwoColumns (D v₀) (D v₁) := by
    apply ContinuousLinearMap.ext
    intro x
    change D (x.1 • v₀ + x.2 • v₁) = x.1 • D v₀ + x.2 • D v₁
    simp only [map_add, map_smul]
  rw [he]
  exact norm_physicalTwoColumns_le _ _

theorem norm_physicalTwoColumns_phase_error_le
    (A B : X →L[ℝ] ℝ) (v₀ v₁ : X) {ε : ℝ} (hε : 0 ≤ ε)
    (h₀ : |A v₀ - 1| ≤ ε) (h₁ : |B v₁ - 1| ≤ ε)
    (h₀₁ : B v₀ = 0) (h₁₀ : A v₁ = 0) :
    ‖(A.prod B).comp (physicalTwoColumns v₀ v₁) - ContinuousLinearMap.id ℝ Point‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  change ‖(A (x.1 • v₀ + x.2 • v₁), B (x.1 • v₀ + x.2 • v₁)) - x‖ ≤ _
  have he : (A (x.1 • v₀ + x.2 • v₁), B (x.1 • v₀ + x.2 • v₁)) - x =
      (x.1 * (A v₀ - 1), x.2 * (B v₁ - 1)) := by
    apply Prod.ext
    · change A (x.1 • v₀ + x.2 • v₁) - x.1 = x.1 * (A v₀ - 1)
      simp only [map_add, map_smul, h₁₀, smul_eq_mul]
      ring
    · change B (x.1 • v₀ + x.2 • v₁) - x.2 = x.2 * (B v₁ - 1)
      simp only [map_add, map_smul, h₀₁, smul_eq_mul]
      ring
  have hx₀ : |x.1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le x
  have hx₁ : |x.2| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le x
  rw [he, Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hx₀ h₀ (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hx₁ h₁ (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
