module

public import JainFirst.PaperFaithful.Pearl2.DiagonalHighCount
public import JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighCount
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighMatching
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames

/-! The physical high-unary matching corridor avoids every critical-point patch. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped BigOperators LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The bounds on the three actual affine ratios along a high matching
segment. The coordinate with index two is the nonzero pivot. -/
structure HighCorridor (q : ProjectiveTrine) : Prop where
  pivot : q ∈ affineOpen 2
  zero_bound : |affineChart (2 : Fin 4) q (0 : Fin 3)| ≤ 1
  one_lower : 1 / 3 ≤ affineChart (2 : Fin 4) q (1 : Fin 3)
  one_upper : affineChart (2 : Fin 4) q (1 : Fin 3) ≤ 5
  three_bound : |affineChart (2 : Fin 4) q (2 : Fin 3)| ≤ 1

private theorem mass_chart_ratio (q : ProjectiveTrine) (hq : q ∈ affineOpen 2) (j : Fin 3) :
    projectiveMass q ((2 : Fin 4).succAbove j) =
      (affineChart (2 : Fin 4) q j) ^ 2 * projectiveMass q 2 := by
  induction q using Projectivization.ind with
  | h v hv =>
    have h2 := (mk_mem_affineOpen_iff 2 v hv).1 hq
    have hD : v ⬝ᵥ v ≠ 0 := dotProduct_self_eq_zero.not.mpr hv
    simp only [projectiveMass, projector_mk, rankOneProjector_apply, affineChart_mk]
    field_simp [h2, hD]

/-- All masses in the relevant corridor are below the actual patch
support threshold. The new field there has its exact diagonal rates. -/
theorem HighCorridor.mass_small {q : ProjectiveTrine} (h : HighCorridor q) (k : Fin 4) :
    projectiveMass q k ≤ 100 / 101 := by
  let P := projectiveMass q
  have hp (k) : 0 ≤ P k := projectiveMass_nonneg q k
  have hsum := projectiveMass_sum q
  have h0 := mass_chart_ratio q h.pivot 0
  have h1 := mass_chart_ratio q h.pivot 1
  have h3 := mass_chart_ratio q h.pivot 2
  change P 0 = (affineChart (2 : Fin 4) q (0 : Fin 3)) ^ 2 * P 2 at h0
  change P 1 = (affineChart (2 : Fin 4) q (1 : Fin 3)) ^ 2 * P 2 at h1
  change P 3 = (affineChart (2 : Fin 4) q (2 : Fin 3)) ^ 2 * P 2 at h3
  have hpair : P 1 + P 2 ≤ 1 := by
    have he : P 1 + P 2 ≤ ∑ j, P j := by
      rw [← Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hp i)
    exact he.trans_eq hsum
  have h1_sq_lower : (1 / 9 : ℝ) ≤ (affineChart (2 : Fin 4) q (1 : Fin 3)) ^ 2 := by
    nlinarith only [h.one_lower, sq_nonneg (affineChart (2 : Fin 4) q (1 : Fin 3) - 1 / 3)]
  have h1_sq_upper : (affineChart (2 : Fin 4) q (1 : Fin 3)) ^ 2 ≤ 25 := by
    have hProd := mul_nonneg (sub_nonneg.2 h.one_upper) (by linarith only [h.one_lower] :
      0 ≤ 5 + affineChart (2 : Fin 4) q (1 : Fin 3))
    nlinarith only [hProd]
  have hLOW := mul_le_mul_of_nonneg_right h1_sq_lower (hp 2)
  have hHIGH := mul_le_mul_of_nonneg_right h1_sq_upper (hp 2)
  rw [← h1] at hLOW hHIGH
  have hB₂ : P 2 ≤ 100 / 101 := by linarith only [hLOW, hpair]
  have hB₁ : P 1 ≤ 100 / 101 := by linarith only [hHIGH, hpair]
  have h0' : P 0 ≤ P 2 := by
    rw [h0]
    have hsq : (affineChart (2 : Fin 4) q (0 : Fin 3)) ^ 2 ≤ 1 := by
      have he : (affineChart (2 : Fin 4) q (0 : Fin 3)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        sq_le_sq.2 (by simpa only [abs_one] using h.zero_bound)
      simpa only [one_pow] using he
    exact mul_le_of_le_one_left (hp 2) hsq
  have h3' : P 3 ≤ P 2 := by
    rw [h3]
    have hsq : (affineChart (2 : Fin 4) q (2 : Fin 3)) ^ 2 ≤ 1 := by
      have he : (affineChart (2 : Fin 4) q (2 : Fin 3)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        sq_le_sq.2 (by simpa only [abs_one] using h.three_bound)
      simpa only [one_pow] using he
    exact mul_le_of_le_one_left (hp 2) hsq
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with (rfl | rfl | rfl | rfl)
  · exact h0'.trans hB₂
  · exact hB₁
  · exact hB₂
  · exact h3'.trans hB₂

private theorem sqrt_three_bounds : (3 / 2 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 3
  constructor
  · by_contra h
    have he := mul_nonneg (sub_nonneg.2 (le_of_not_gt h))
      (by linarith only [hp] : 0 ≤ (3 / 2 : ℝ) + Real.sqrt 3)
    nlinarith only [he, hs]
  · by_contra h
    have he := mul_nonneg (sub_nonneg.2 (le_of_not_gt h))
      (by linarith only [hp] : 0 ≤ Real.sqrt 3 + 2)
    nlinarith only [he, hs]

private theorem lowerSlope_ge_third (i : Fin 3) (hA : axisA i ≠ 0) :
    1 / 3 ≤ lowerSlope i := by
  have hi : i = 1 ∨ i = 2 := by
    have hi := (axisA_ne_zero_iff i).1 hA
    omega
  rcases hi with rfl | rfl
  · rw [lowerSlope_one]
    have hinv : (Real.sqrt 3)⁻¹ ≤ 2 / 3 := by
      rw [← one_div]
      apply (div_le_iff₀ (by positivity)).2
      linarith only [sqrt_three_bounds.1]
    linarith only [hinv]
  · rw [lowerSlope_two]
    linarith only [show 0 < (Real.sqrt 3)⁻¹ by positivity]

private theorem upperSlope_le_five (j : Fin 3) : upperSlope j ≤ 5 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with (rfl | rfl | rfl)
  · rw [upperSlope_zero]
    norm_num
  · rw [upperSlope_one]
    linarith only [sqrt_three_bounds.2]
  · rw [upperSlope_two]
    linarith only [Real.sqrt_nonneg 3]

private theorem lower_abs_high_ratio_le_one (i : Fin 3) (hA : axisA i ≠ 0) :
    |axisB i / axisA i| ≤ 1 := by
  have hi : i = 1 ∨ i = 2 := by
    have hi := (axisA_ne_zero_iff i).1 hA
    omega
  rcases hi with rfl | rfl
  · change |(-(1 / 2) : ℝ) / (Real.sqrt 3 / 2)| ≤ 1
    rw [abs_div, abs_of_nonpos (by norm_num : (-(1 / 2) : ℝ) ≤ 0), abs_of_pos (by positivity)]
    exact (div_le_one₀ (by positivity)).2 (by linarith only [sqrt_three_bounds.1])
  · change |(-(1 / 2) : ℝ) / -(Real.sqrt 3 / 2)| ≤ 1
    rw [abs_div, abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact (div_le_one₀ (by positivity)).2 (by linarith only [sqrt_three_bounds.1])

/-- Every actual diagonal match stays in the corridor throughout its
whole finite segment. -/
theorem Match.diagonalPath_corridor {i j : Fin 3} (a : Match i j)
    {t : ℝ} (ht : t ∈ Icc 0 a.duration.val) :
    HighCorridor (diagonalFlow t (lowerPoint i a.lowerPhase)) := by
  let q := diagonalFlow t (lowerPoint i a.lowerPhase)
  have hPivot : q ∈ affineOpen 2 :=
    (diagonalAction_affineOpen 2 t _).2 ((lower_pivot_two i _).2 a.axisA_ne_zero)
  have hLow (k : Fin 3) := diagonalFlow_chart (2 : Fin 4) t (lowerPoint i a.lowerPhase) k
  simp only [lower_chart] at hLow
  have h0 := hLow (0 : Fin 3)
  have h1 := hLow (1 : Fin 3)
  have h3 := hLow (2 : Fin 3)
  norm_num [weight, Fin.succAbove] at h0 h1 h3
  obtain ⟨hd0, hd1, _⟩ := (diagonal_matching_matrix_iff i j a.axisA_ne_zero _ _ _).1 a.attachment
  refine ⟨hPivot, ?_, ?_, ?_, ?_⟩
  · rw [h0, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h₀abs := congrArg abs hd0
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_one] at h₀abs
    calc
      Real.exp (2 * t) * |a.lowerPhase / axisA i| ≤
          Real.exp (2 * a.duration.val) * |a.lowerPhase / axisA i| :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by norm_num))) (abs_nonneg _)
      _ = 1 := h₀abs
  · rw [h1]
    have hexp : 1 ≤ Real.exp t := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht.1
    exact (lowerSlope_ge_third i a.axisA_ne_zero).trans
      (le_mul_of_one_le_left (lowerSlope_pos i a.axisA_ne_zero).le hexp)
  · rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2)
      (lowerSlope_pos i a.axisA_ne_zero).le) (hd1.trans_le (upperSlope_le_five j))
  · rw [h3, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-t) ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.2 ht.1)
    exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans
      (by simpa only [one_mul] using lower_abs_high_ratio_le_one i a.axisA_ne_zero)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
