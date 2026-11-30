module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryPolynomials
import Mathlib.RingTheory.Coprime.Lemmas

/-! Exact vanishing orders determine the zero-disc binary cup line. -/

public noncomputable section

open Polynomial

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

def sharedBinaryCupPolynomial (i j : ℕ) : ℝ[X] :=
  (X + C 1) ^ i * (X - C 1) ^ j

theorem sharedBinaryCupPolynomial_monic (i j : ℕ) : (sharedBinaryCupPolynomial i j).Monic :=
  ((monic_X_add_C (1 : ℝ)).pow i).mul ((monic_X_sub_C (1 : ℝ)).pow j)

theorem sharedBinaryCupPolynomial_degree (i j : ℕ) : (sharedBinaryCupPolynomial i j).natDegree = i + j := by
  unfold sharedBinaryCupPolynomial
  rw [natDegree_mul ((monic_X_add_C (1 : ℝ)).pow i).ne_zero ((monic_X_sub_C (1 : ℝ)).pow j).ne_zero,
    (monic_X_add_C (1 : ℝ)).natDegree_pow, (monic_X_sub_C (1 : ℝ)).natDegree_pow,
    natDegree_X_add_C, natDegree_X_sub_C, mul_one, mul_one]

private theorem low_coeffs_mul_X (P : ℝ[X]) (n : ℕ) (hn : P.coeff 0 ≠ 0) :
    (X ^ n * P).coeff n ≠ 0 ∧ ∀ d < n, (X ^ n * P).coeff d = 0 := by
  constructor
  · have he : (X ^ n * P).coeff n = P.coeff 0 := by
      simpa only [zero_add] using coeff_X_pow_mul P n 0
    exact he.symm ▸ hn
  · intro d hd
    rw [coeff_X_pow_mul', ite_eq_right hd.not_ge]

private theorem translate_lower (i j : ℕ) :
    (sharedBinaryCupPolynomial i j).comp (X - C 1) = X ^ i * (X - C 2) ^ j := by
  have h : (X - C (1 : ℝ) : ℝ[X]) - C 1 = X - C 2 := by
    rw [sub_sub, ← map_add]
    norm_num
  simp only [sharedBinaryCupPolynomial, mul_comp, pow_comp, add_comp, sub_comp, X_comp, C_comp, sub_add_cancel, h]

private theorem translate_upper (i j : ℕ) :
    (sharedBinaryCupPolynomial i j).comp (X + C 1) = X ^ j * (X + C 2) ^ i := by
  have h : (X + C (1 : ℝ) : ℝ[X]) + C 1 = X + C 2 := by
    rw [add_assoc, ← map_add]
    norm_num
  simp only [sharedBinaryCupPolynomial, mul_comp, pow_comp, add_comp, sub_comp, X_comp, C_comp,
    add_sub_cancel_right, h, mul_comm]

theorem sharedBinaryCupPolynomial_left_order (i j : ℕ) :
    let P := (sharedBinaryCupPolynomial i j).comp (X - C 1)
    P.coeff i ≠ 0 ∧ ∀ d < i, P.coeff d = 0 := by
  dsimp only
  rw [translate_lower]
  apply low_coeffs_mul_X
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (by norm_num)

theorem sharedBinaryCupPolynomial_right_order (i j : ℕ) :
    let P := (sharedBinaryCupPolynomial i j).comp (X + C 1)
    P.coeff j ≠ 0 ∧ ∀ d < j, P.coeff d = 0 := by
  dsimp only
  rw [translate_upper]
  apply low_coeffs_mul_X
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_C]
  exact pow_ne_zero _ (by norm_num)

private theorem translate_dvd (P : ℝ[X]) (a : ℝ) (i : ℕ)
    (h : X ^ i ∣ P.comp (X - C a)) : (X + C a) ^ i ∣ P := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q.comp (X + C a), ?_⟩
  have he := congrArg (fun q : ℝ[X] ↦ q.comp (X + C a)) hQ
  simpa [comp_assoc, sub_comp, mul_comp, pow_comp] using he

/-- A polynomial of the expected degree with the two prescribed lower
vanishing orders is on the explicit cup line. -/
theorem sharedBinaryCupPolynomial_exhaustive (P : ℝ[X]) (hP : P ≠ 0) (i j : ℕ)
    (hdeg : P.natDegree = i + j)
    (hL : ∀ d < i, (P.comp (X - C 1)).coeff d = 0)
    (hR : ∀ d < j, (P.comp (X + C 1)).coeff d = 0) :
    ∃ c : ℝ, P = C c * sharedBinaryCupPolynomial i j := by
  have h₁ := translate_dvd P 1 i (X_pow_dvd_iff.2 hL)
  have h₂ : (X - C (1 : ℝ)) ^ j ∣ P := by
    have hX : X ^ j ∣ P.comp (X - C (-1 : ℝ)) := (X_pow_dvd_iff).2 (by simpa using hR)
    simpa [sub_eq_add_neg] using translate_dvd P (-1) j hX
  have hcop : IsCoprime (X + C (1 : ℝ)) (X - C 1) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub
      (a := (-1 : ℝ)) (b := 1) (by exact (by norm_num : (-1 : ℝ) - 1 ≠ 0).isUnit))
  obtain ⟨Q, hQ⟩ := (hcop.pow (m := i) (n := j)).mul_dvd h₁ h₂
  change P = sharedBinaryCupPolynomial i j * Q at hQ
  have hne : Q ≠ 0 := fun h ↦ hP (by simp [hQ, h])
  have hD : Q.natDegree = 0 := by
    have hdeg' := congrArg natDegree hQ
    rw [natDegree_mul (sharedBinaryCupPolynomial_monic i j).ne_zero hne,
      sharedBinaryCupPolynomial_degree, hdeg] at hdeg'
    omega
  exact ⟨Q.coeff 0, hQ.trans ((congrArg (sharedBinaryCupPolynomial i j * ·)
    (eq_C_of_natDegree_eq_zero hD)).trans (mul_comm _ _))⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
