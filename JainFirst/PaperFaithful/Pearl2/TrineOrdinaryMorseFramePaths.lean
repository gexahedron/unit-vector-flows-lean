module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProjectiveFamilySmooth
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseFrames
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-! Smooth ordinary Morse-coordinate paths that agree with the exact
classical-count models for small qualified parameters. Only the individual
matrix determinants are used to extend across the identity parameter. -/

public noncomputable section

open Filter Function Matrix Metric Projectivization Set TauCeti
open scoped BigOperators ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "V" => (Fin 4 → ℝ)
local notation "RP3" => ℙ ℝ V
local notation "I₃" => 𝓘(ℝ, Fin 3 → ℝ)

private theorem modelMatrix_zero (a : Fin 3) : rowMatrix 0 (modelRows a) = 1 := by
  ext j k
  simp [rowMatrix, interpolatedRow, modelRows, Matrix.one_apply]

private theorem contDiff_modelMatrix_entry (a : Fin 3) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ rowMatrix t (modelRows a) i j) := by
  simp only [rowMatrix, Matrix.of_apply, interpolatedRow]
  fun_prop

private theorem contDiff_inverse_entry {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun t ↦ M t i j)) (hdet : ∀ t, (M t).det ≠ 0)
    (i j : Fin 4) : ContDiff ℝ ∞ (fun t ↦ (M t)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  apply ((ContDiff.matrix_det hM).inv hdet).mul
  simp only [Matrix.adjugate_apply]
  apply ContDiff.matrix_det
  intro k b
  by_cases hk : k = j
  · subst k
    simpa using (contDiff_const (c := (Pi.single i (1 : ℝ) : V) b))
  · simpa [Matrix.updateRow_apply, hk, Ne.symm hk] using hM k b

private theorem contDiff_matrix_mulVec {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun t : ℝ ↦ M t i j)) :
    ContDiff ℝ ∞ (fun q : ℝ × V ↦ M q.1 *ᵥ q.2) := by
  apply contDiff_pi.2
  intro i
  change ContDiff ℝ ∞ (fun q : ℝ × V ↦ ∑ j : Fin 4, M q.1 i j * q.2 j)
  apply ContDiff.sum
  intro j _
  exact ((hM i j).comp contDiff_fst).mul ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) j).comp contDiff_snd)

private theorem exists_clock (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ t, c t ∈ ball 0 ρ) ∧ ∀ t, |t| < ρ / 4 → c t = t := by
  let b : ContDiffBump (0 : ℝ) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  refine ⟨fun t ↦ b t * t, b.contDiff.mul contDiff_id, ?_, ?_⟩
  · intro t
    rw [mem_ball, Real.dist_eq, sub_zero]
    by_cases ht : |t| < ρ / 2
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt
        (ht.trans (by linarith))
    · have hb : b t = 0 := b.zero_of_le_dist (by
        simpa [b, Real.dist_eq] using le_of_not_gt ht)
      simp [hb, hρ]
  · intro t ht
    have hb := b.one_of_mem_closedBall (by
      simpa [b, Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp [hb]

/-- The candidate triple extends to a single family smooth in time and
space, with smooth inverse, equal to the identity at time zero. It agrees
with the selected incidence models on the exact small determinant locus. -/
theorem exists_smooth_frameModel_paths :
    ∃ η > 0, ∃ D : ℝ → Fin 3 → ProjectiveDiffeomorph,
      (∀ a, ContMDiff (𝓘(ℝ).prod I₃) I₃ ∞ (fun q : ℝ × RP3 ↦ D q.1 a q.2)) ∧
      (∀ a, ContMDiff (𝓘(ℝ).prod I₃) I₃ ∞ (fun q : ℝ × RP3 ↦ (D q.1 a).symm q.2)) ∧
      (∀ a q, D 0 a q = q) ∧
      ∀ t, |t| < η → ∀ h : IndependentFrames t, D t = frameModels t h := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a : Fin 3, (rowMatrix t (modelRows a)).det ≠ 0 := by
    refine eventually_all.2 fun a ↦ ?_
    have h := (ContDiff.matrix_det (contDiff_modelMatrix_entry a)).continuous.continuousAt
      (x := (0 : ℝ))
    have hEventually : ∀ᶠ x : ℝ in 𝓝 (rowMatrix 0 (modelRows a)).det, x ≠ 0 := by
      rw [modelMatrix_zero, Matrix.det_one]
      exact isOpen_compl_singleton.mem_nhds (by simp)
    exact h.tendsto.eventually hEventually
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.1 hnear
  obtain ⟨c, hc, hcBound, hcEq⟩ := exists_clock ρ hρ
  let M (a : Fin 3) (t : ℝ) := rowMatrix (c t) (modelRows a)
  have hM (a : Fin 3) (i j : Fin 4) : ContDiff ℝ ∞ (fun t : ℝ ↦ M a t i j) :=
    (contDiff_modelMatrix_entry a i j).comp hc
  have hdet (a : Fin 3) (t : ℝ) : (M a t).det ≠ 0 := hBall (hcBound t) a
  let A (t : ℝ) (a : Fin 3) : V ≃ₗ[ℝ] V :=
    (M a t).toLinearEquiv (Pi.basisFun ℝ (Fin 4)) (isUnit_iff_ne_zero.2 (hdet a t))
  let D (t : ℝ) (a : Fin 3) : ProjectiveDiffeomorph := mapDiffeomorph (A t a) ∞
  refine ⟨ρ / 4, by positivity, D, ?_, ?_, ?_, ?_⟩
  · intro a
    apply contMDiff_projectiveFamily (fun t ↦ A t a)
    have he (q : ℝ × V) : A q.1 a q.2 = M a q.1 *ᵥ q.2 := by
      simp only [A, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
    simpa only [he] using contDiff_matrix_mulVec (M := M a) (hM a)
  · intro a
    change ContMDiff (𝓘(ℝ).prod I₃) I₃ ∞
      (fun q : ℝ × RP3 ↦ (mapDiffeomorph (A q.1 a) ∞).symm q.2)
    simp only [mapDiffeomorph_symm]
    apply contMDiff_projectiveFamily (fun t ↦ (A t a).symm)
    have he (q : ℝ × V) : (A q.1 a).symm q.2 = (M a q.1)⁻¹ *ᵥ q.2 := by
      change Matrix.toLin (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (M a q.1)⁻¹ q.2 = _
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
    simpa only [he] using contDiff_matrix_mulVec (M := fun t ↦ (M a t)⁻¹)
      (contDiff_inverse_entry (hM a) (hdet a))
  · intro a q
    have hc0 := hcEq 0 (by simpa using (div_pos hρ (by norm_num : (0 : ℝ) < 4)))
    have hA : A 0 a = LinearEquiv.refl ℝ V := by
      ext v
      simp only [A, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply,
        LinearEquiv.refl_apply, M, hc0, modelMatrix_zero, Matrix.one_mulVec]
    change mapDiffeomorph (A 0 a) ∞ q = q
    rw [hA, coe_mapDiffeomorph]
    exact congrFun map_id q
  · intro t ht hv
    funext a
    have he : A t a = rowEquiv t hv (modelRows a) := by
      ext v
      simp only [A, rowEquiv, Matrix.toLinearEquiv_apply, M, hcEq t ht]
    change mapDiffeomorph (A t a) ∞ = mapDiffeomorph (rowEquiv t hv (modelRows a)) ∞
    rw [he]

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
