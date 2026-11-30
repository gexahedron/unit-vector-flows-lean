module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveRates
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveRates

/-! Strict Rayleigh descent of the specified rates off the coordinate axes. -/

public noncomputable section

open Function Set
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

private theorem patchedRate_active (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {k : Fin 4} (hk : 100 / 101 < p k) (i : Fin 4) :
    patchedRate p i = (1 - axisCutoff (p k)) * i.val + axisCutoff (p k) * axisRate p k i := by
  have hz (j : Fin 4) (hj : j ≠ k) : axisCutoff (p j) = 0 :=
    axisCutoff_zero (other_mass_small p hp hs hk hj)
  have ha : ∑ j, axisCutoff (p j) = axisCutoff (p k) :=
    Finset.sum_eq_single k (fun j _ hj ↦ hz j hj) (by simp)
  unfold patchedRate
  rw [ha, Finset.sum_eq_single k]
  · intro j _ hj
    rw [hz j hj, zero_mul]
  · simp

private theorem axisRate_strict_of_pivot (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {k i j : Fin 4} (hk : 1 / 2 < p k)
    (hij : i < j) (hPivot : i = k ∨ j = k) : axisRate p k i < axisRate p k j := by
  have h := abs_lt.1 (axisRate_anchor_abs_lt_one p hp hs k hk)
  rcases hPivot with rfl | rfl
  · have he : axisRate p i j = 1 := by
      simp [axisRate, signRate, (ne_of_lt hij).symm, hij, not_lt_of_ge hij.le]
    exact h.2.trans_eq he.symm
  · have he : axisRate p j i = -1 := by simp [axisRate, signRate, ne_of_lt hij, hij]
    exact he.trans_lt h.1

private theorem patchedRate_strict_of_active_pivot (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {k i j : Fin 4} (hk : 100 / 101 < p k)
    (hij : i < j) (hPivot : i = k ∨ j = k) : patchedRate p i < patchedRate p j := by
  rw [patchedRate_active p hp hs hk i, patchedRate_active p hp hs hk j]
  have hℝ : (i.val : ℝ) < j.val := by exact_mod_cast hij
  by_cases hβ : axisCutoff (p k) = 0
  · simpa [hβ] using hℝ
  have hβpos : 0 < axisCutoff (p k) :=
    lt_of_le_of_ne (axisCutoff_nonneg _) (fun h ↦ hβ h.symm)
  have hstrict := axisRate_strict_of_pivot p hp hs (by linarith only [hk]) hij hPivot
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hℝ.le (sub_nonneg.2 (axisCutoff_le_one _)))
    (mul_lt_mul_of_pos_left hstrict hβpos)

/-- At any nonaxis point some pair of positive masses sees strictly
different rates. -/
theorem patchedRate_strict_on_some_positive_pair (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hpair : ∃ i j : Fin 4, i ≠ j ∧ 0 < p i ∧ 0 < p j) :
    ∃ i j : Fin 4, i < j ∧ 0 < p i ∧ 0 < p j ∧ patchedRate p i < patchedRate p j := by
  obtain ⟨a, b, hab, ha, hb⟩ := hpair
  by_cases hActive : ∃ k : Fin 4, 100 / 101 < p k
  · obtain ⟨k, hk⟩ := hActive
    have hkpos : 0 < p k := by linarith only [hk]
    have hAnother : ∃ j : Fin 4, j ≠ k ∧ 0 < p j := by
      by_cases h : a = k
      · exact ⟨b, fun hj ↦ hab (h.trans hj.symm), hb⟩
      · exact ⟨a, h, ha⟩
    obtain ⟨j, hj, hjpos⟩ := hAnother
    rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨j, k, h, hjpos, hkpos, patchedRate_strict_of_active_pivot p hp hs hk h (.inr rfl)⟩
    · exact ⟨k, j, h, hkpos, hjpos, patchedRate_strict_of_active_pivot p hp hs hk h (.inl rfl)⟩
  · have hsmall (k : Fin 4) : p k ≤ 100 / 101 := le_of_not_gt (fun h ↦ hActive ⟨k, h⟩)
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨a, b, h, ha, hb, ?_⟩
      rw [patchedRate_outside p hsmall, patchedRate_outside p hsmall]
      exact_mod_cast h
    · refine ⟨b, a, h, hb, ha, ?_⟩
      rw [patchedRate_outside p hsmall, patchedRate_outside p hsmall]
      exact_mod_cast h

def rateCovariance (p : Fin 4 → ℝ) : ℝ :=
  (∑ i, p i * i.val * patchedRate p i) -
    (∑ i, p i * i.val) * (∑ i, p i * patchedRate p i)

theorem rateCovariance_pos (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hpair : ∃ i j : Fin 4, i ≠ j ∧ 0 < p i ∧ 0 < p j) :
    0 < rateCovariance p := by
  let g := patchedRate p
  let term (i j : Fin 4) : ℝ := p i * p j * ((i.val : ℝ) - j.val) * (g i - g j)
  have hTerm (i j : Fin 4) : 0 ≤ term i j := by
    have hg := patchedRate_mono p hp hs
    have hpij := mul_nonneg (hp i) (hp j)
    rcases le_total i j with hij | hji
    · have h₁ : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hpij (sub_nonpos.2 h₁)) (sub_nonpos.2 (hg hij))
    · have h₁ : (j.val : ℝ) ≤ i.val := by exact_mod_cast hji
      exact mul_nonneg (mul_nonneg hpij (sub_nonneg.2 h₁)) (sub_nonneg.2 (hg hji))
  obtain ⟨i, j, hij, hi, hj, hstrict⟩ := patchedRate_strict_on_some_positive_pair p hp hs hpair
  have hijℝ : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hOne : 0 < term i j :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hi hj) (sub_neg.2 hijℝ))
      (sub_neg.2 hstrict)
  have hRow : 0 < ∑ j, term i j :=
    Finset.sum_pos' (fun k _ ↦ hTerm i k) ⟨j, Finset.mem_univ _, hOne⟩
  have hAll : 0 < ∑ i, ∑ j, term i j :=
    Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ hTerm k l))
      ⟨i, Finset.mem_univ _, hRow⟩
  have he : (∑ i, ∑ j, term i j) = 2 * rateCovariance p := by
    unfold rateCovariance
    simp only [term, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four] at hs
    linear_combination (2 * (p 0 * ((0 : Fin 4).val : ℝ) * g 0 +
      p 1 * ((1 : Fin 4).val : ℝ) * g 1 + p 2 * ((2 : Fin 4).val : ℝ) * g 2 +
      p 3 * ((3 : Fin 4).val : ℝ) * g 3)) * hs
  linarith only [he, hAll]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
