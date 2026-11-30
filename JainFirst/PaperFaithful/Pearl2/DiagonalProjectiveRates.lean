module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveRates
public import JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveFlow
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveRates
import all TauCeti.Geometry.Manifold.Projectivization.Projector

/-! Smooth, specified diagonal rates on the actual projective manifold. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

def projectiveMass (q : ProjectiveTrine) (i : Fin 4) : ℝ := projector q i i

theorem projectiveMass_nonneg (q : ProjectiveTrine) (i : Fin 4) : 0 ≤ projectiveMass q i := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [projectiveMass, projector_mk, rankOneProjector_apply]
    apply div_nonneg (mul_self_nonneg _)
    unfold dotProduct
    exact Finset.sum_nonneg (fun _ _ ↦ mul_self_nonneg _)

theorem projectiveMass_sum (q : ProjectiveTrine) : ∑ i, projectiveMass q i = 1 := by
  induction q using Projectivization.ind with
  | h v hv =>
    simp only [projectiveMass, projector_mk, rankOneProjector_apply]
    rw [← Finset.sum_div]
    change (v ⬝ᵥ v) / (v ⬝ᵥ v) = 1
    exact div_self (dotProduct_self_eq_zero.not.mpr hv)

theorem projectiveMass_zero_iff (q : ProjectiveTrine) (i : Fin 4) :
    projectiveMass q i = 0 ↔ q ∉ affineOpen i :=
  projector_apply_self_eq_zero_iff

theorem projectiveMass_contMDiff (i : Fin 4) :
    ContMDiff 𝕀 𝓘(ℝ) ∞ (fun q : ProjectiveTrine ↦ projectiveMass q i) := by
  have he : ContDiff ℝ ∞ (fun Q : Fin 4 × Fin 4 → ℝ ↦ Q (i, i)) :=
    contDiff_apply ℝ (fun _ : Fin 4 × Fin 4 ↦ ℝ) (i, i)
  exact he.contMDiff.comp (contMDiff_projector ∞)

private theorem contMDiff_sum_four (f : Fin 4 → ProjectiveTrine → ℝ)
    (h : ∀ k, ContMDiff 𝕀 𝓘(ℝ) ∞ (f k)) :
    ContMDiff 𝕀 𝓘(ℝ) ∞ (fun q ↦ ∑ i, f i q) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

private theorem cutoff_mass_contMDiff (k : Fin 4) :
    ContMDiff 𝕀 𝓘(ℝ) ∞ (fun q : ProjectiveTrine ↦ axisCutoff (projectiveMass q k)) :=
  axisCutoff_contDiff.contMDiff.comp (projectiveMass_contMDiff k)

private theorem signed_mass_contMDiff (k : Fin 4) :
    ContMDiff 𝕀 𝓘(ℝ) ∞ (fun q : ProjectiveTrine ↦ signedMass (projectiveMass q) k) :=
  contMDiff_sum_four _ fun j ↦ contMDiff_const.mul (projectiveMass_contMDiff j)

private theorem weighted_axis_rate_contMDiff (k i : Fin 4) :
    ContMDiff 𝕀 𝓘(ℝ) ∞ (fun q : ProjectiveTrine ↦
      axisCutoff (projectiveMass q k) * axisRate (projectiveMass q) k i) := by
  by_cases h : i = k
  · subst i
    have he : (fun q : ProjectiveTrine ↦
          axisCutoff (projectiveMass q k) * axisRate (projectiveMass q) k k) =
        fun q ↦ -(axisCutoff (projectiveMass q k) / projectiveMass q k) *
          signedMass (projectiveMass q) k := by
      funext q
      simp [axisRate, signRate, div_eq_mul_inv]
      ring
    rw [he]
    exact (axisCutoff_div_contDiff.contMDiff.comp (projectiveMass_contMDiff k)).neg.mul
      (signed_mass_contMDiff k)
  · simp only [axisRate, ite_eq_right h, sub_zero]
    exact (cutoff_mass_contMDiff k).mul (contMDiff_const (c := signRate k i))

def projectiveRate (q : ProjectiveTrine) (i : Fin 4) : ℝ := patchedRate (projectiveMass q) i

theorem projectiveRate_contMDiff (i : Fin 4) :
    ContMDiff 𝕀 𝓘(ℝ) ∞ (fun q : ProjectiveTrine ↦ projectiveRate q i) := by
  have hsum := contMDiff_sum_four _ cutoff_mass_contMDiff
  have haxis := contMDiff_sum_four _ (fun k ↦ weighted_axis_rate_contMDiff k i)
  exact ((contMDiff_const.sub hsum).mul contMDiff_const).add haxis

theorem projectiveRate_mono (q : ProjectiveTrine) : Monotone (projectiveRate q) :=
  patchedRate_mono _ (projectiveMass_nonneg q) (projectiveMass_sum q)

theorem projectiveRate_outside (q : ProjectiveTrine)
    (hq : ∀ k, projectiveMass q k ≤ 100 / 101) (i : Fin 4) : projectiveRate q i = weight i :=
  patchedRate_outside _ hq i

theorem projectiveRate_near_axis (q : ProjectiveTrine) {k : Fin 4}
    (hq : 201 / 202 ≤ projectiveMass q k) (i : Fin 4) :
    projectiveRate q i = axisRate (projectiveMass q) k i :=
  patchedRate_near_axis _ (projectiveMass_nonneg q) (projectiveMass_sum q) hq i

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
