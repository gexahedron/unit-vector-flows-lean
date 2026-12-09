module

public import JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates

/-! Exact masses in a physical projective affine chart. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped BigOperators LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def chartNorm (k : Fin 4) (q : ProjectiveTrine) : ℝ :=
  1 + ∑ j : Fin 3, (affineChart k q j) ^ 2

theorem chartNorm_pos (k : Fin 4) (q : ProjectiveTrine) : 0 < chartNorm k q := by
  unfold chartNorm
  positivity

private theorem projectiveMass_mk_sq (v : Fin 4 → ℝ) (hv : v ≠ 0) (i : Fin 4) :
    projectiveMass (Projectivization.mk ℝ v hv) i = (v i) ^ 2 / (v ⬝ᵥ v) := by
  rw [projectiveMass, projector_mk, rankOneProjector_apply, pow_two]

/-- The normalized mass at the pivot and the normalized masses of all
other coordinates are the literal size ratios in the chart. -/
theorem chart_masses (k : Fin 4) (q : ProjectiveTrine) (hq : q ∈ affineOpen k) :
    projectiveMass q k = 1 / chartNorm k q ∧
      ∀ j : Fin 3, projectiveMass q (k.succAbove j) =
        (affineChart k q j) ^ 2 / chartNorm k q := by
  let z := affineChart k q
  let v : Fin 4 → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) k 1 z
  have hv : v ≠ 0 := Fin.insertNth_one_ne_zero k z
  have hrepr : Projectivization.mk ℝ v hv = q := by
    rw [← affineChart_symm_apply]
    exact (affineChart (K := ℝ) k).left_inv (by rwa [affineChart_source])
  have hD : v ⬝ᵥ v = chartNorm k q := by
    unfold chartNorm dotProduct
    rw [Fin.sum_univ_succAbove _ k]
    simp [v, z, pow_two]
  refine ⟨?_, ?_⟩
  · have he := projectiveMass_mk_sq v hv k
    rw [hrepr, hD] at he
    simpa [v] using he
  · intro j
    have he := projectiveMass_mk_sq v hv (k.succAbove j)
    rw [hrepr, hD] at he
    simpa [v, z] using he

/-- The correction for differentiating the Euclidean normalization of
the chart is the difference from the mass-weighted average rate. -/
theorem chart_rate_sum (k : Fin 4) (q : ProjectiveTrine) (hq : q ∈ affineOpen k) :
    ∑ j : Fin 3, (projectiveRate q k - projectiveRate q (k.succAbove j)) *
        (affineChart k q j) ^ 2 =
      (projectiveRate q k - ∑ i, projectiveMass q i * projectiveRate q i) * chartNorm k q := by
  obtain ⟨hp, h⟩ := chart_masses k q hq
  rw [Fin.sum_univ_succAbove _ k, hp]
  simp_rw [h]
  simp only [Fin.sum_univ_three]
  have hD : chartNorm k q ≠ 0 := (chartNorm_pos k q).ne'
  have he : chartNorm k q = 1 + (affineChart k q (0 : Fin 3)) ^ 2 +
      (affineChart k q (1 : Fin 3)) ^ 2 + (affineChart k q (2 : Fin 3)) ^ 2 := by
    unfold chartNorm
    rw [Fin.sum_univ_three]
    ring
  field_simp [hD]
  rw [he]
  ring

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
