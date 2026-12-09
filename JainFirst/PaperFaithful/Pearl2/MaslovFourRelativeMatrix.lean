module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourCollisionInterpolation
import all JainFirst.J0ProjectiveInterpolation
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Local comparisons between two actual triple interpolations. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private theorem continuousWithinAt_det_two
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ} {z : ℂ}
    (hA : ∀ i j, ContinuousWithinAt (fun w ↦ A w i j) s z) :
    ContinuousWithinAt (fun w ↦ (A w).det) s z := by
  simp only [Matrix.det_fin_two]
  exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

private theorem continuousWithinAt_inv_two
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ} {z : ℂ}
    (hA : ∀ i j, ContinuousWithinAt (fun w ↦ A w i j) s z) (hd : (A z).det ≠ 0)
    (k l : Fin 2) : ContinuousWithinAt (fun w ↦ (A w)⁻¹ k l) s z := by
  have hdet := continuousWithinAt_det_two hA
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases l <;> dsimp
  · exact (hdet.inv₀ hd).mul (hA 1 1)
  · exact (hdet.inv₀ hd).mul (hA 0 1).neg
  · exact (hdet.inv₀ hd).mul (hA 1 0).neg
  · exact (hdet.inv₀ hd).mul (hA 0 0)

private theorem analyticAt_inv_two {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) (hd : (A z).det ≠ 0)
    (k l : Fin 2) : AnalyticAt ℂ (fun w ↦ (A w)⁻¹ k l) z := by
  have hdet : AnalyticAt ℂ (fun w ↦ (A w).det) z := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases l <;> dsimp
  · exact (hdet.inv hd).mul (hA 1 1)
  · exact (hdet.inv hd).mul (hA 0 1).neg
  · exact (hdet.inv hd).mul (hA 1 0).neg
  · exact (hdet.inv hd).mul (hA 0 0)

private theorem mkOfDetNeZero_mul_inv (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hc : (A * B⁻¹).det ≠ 0) :
    GeneralLinearGroup.mkOfDetNeZero (A * B⁻¹) hc =
      GeneralLinearGroup.mkOfDetNeZero A ha * (GeneralLinearGroup.mkOfDetNeZero B hb)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, GeneralLinearGroup.coe_inv]
  rfl

/-- Two local interpolations from the same triple give an actual invertible
relative comparison, analytic even at a common finite-order collision. -/
theorem exists_relative_lift_of_common_local_triple
    (b f q : ℂ → Fin 3 → OnePoint ℂ) (C : Set ℂ) (z : ℂ)
    (A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hAd : (A z).det ≠ 0) (hBd : (B z).det ≠ 0)
    (hAc : ∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z)
    (hBc : ∀ i j, ContinuousWithinAt (fun w ↦ B w i j) (closedBall (0 : ℂ) 1) z)
    (hAa : z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z)
    (hBa : z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ B w i j) z)
    (hAm : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∉ C → ∀ hd : (A w).det ≠ 0,
      ∀ i, GeneralLinearGroup.mkOfDetNeZero (A w) hd • q w i = f w i)
    (hBm : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∉ C → ∀ hd : (B w).det ≠ 0,
      ∀ i, GeneralLinearGroup.mkOfDetNeZero (B w) hd • q w i = b w i) :
    ∃ R : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (R z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ R w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ R w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∉ C → ∀ hd : (R w).det ≠ 0,
        ∀ i, GeneralLinearGroup.mkOfDetNeZero (R w) hd • b w i = f w i := by
  let R (w : ℂ) := A w * (B w)⁻¹
  have hRd : (R z).det ≠ 0 := by
    change (A z * (B z)⁻¹).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero hAd (inv_ne_zero hBd)
  refine ⟨R, hRd, continuousWithinAt_matrix_mul_two hAc (continuousWithinAt_inv_two hBc hBd),
    fun hz ↦ analyticAt_matrix_mul_two (hAa hz) (analyticAt_inv_two (hBa hz) hBd), ?_⟩
  have hAne : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, (A w).det ≠ 0 :=
    (continuousWithinAt_det_two hAc).eventually_ne hAd
  have hBne : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, (B w).det ≠ 0 :=
    (continuousWithinAt_det_two hBc).eventually_ne hBd
  filter_upwards [hAm, hBm, hAne, hBne] with w hwa hwb ha hb
  intro hw hd i
  rw [mkOfDetNeZero_mul_inv _ _ ha hb hd, mul_smul, ← hwb hw hb i, inv_smul_smul, hwa hw ha i]

end JainFirst
