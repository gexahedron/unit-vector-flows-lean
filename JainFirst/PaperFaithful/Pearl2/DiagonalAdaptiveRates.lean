module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Diagonal rates with exact unit speeds at the coordinate critical points

Away from small coordinate neighbourhoods, the rates are the ordinary
degree weights. In the neighbourhood of the k-th axis, the nonpivot
normalized coordinates have exactly the pinned Morse-chart rates.
-/

public noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

def axisCutoff (p : ℝ) : ℝ := Real.smoothTransition (202 * p - 200)

theorem axisCutoff_contDiff : ContDiff ℝ ∞ axisCutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem axisCutoff_nonneg (p : ℝ) : 0 ≤ axisCutoff p := Real.smoothTransition.nonneg _

theorem axisCutoff_le_one (p : ℝ) : axisCutoff p ≤ 1 := Real.smoothTransition.le_one _

theorem axisCutoff_zero {p : ℝ} (hp : p ≤ 100 / 101) : axisCutoff p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hp])

theorem axisCutoff_one {p : ℝ} (hp : 201 / 202 ≤ p) : axisCutoff p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hp])

theorem axisCutoff_div_contDiff : ContDiff ℝ ∞ (fun p ↦ axisCutoff p / p) := by
  apply contDiff_iff_contDiffAt.2
  intro p
  by_cases hp : p = 0
  · subst p
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 100 / 101)] with x hx
    rw [axisCutoff_zero hx.le, zero_div]
  · exact axisCutoff_contDiff.contDiffAt.div contDiffAt_id hp

@[expose] def signRate (k i : Fin 4) : ℝ :=
  if i < k then -1 else if k < i then 1 else 0

private theorem signRate_abs_le_one (k i : Fin 4) : |signRate k i| ≤ 1 := by
  unfold signRate
  split
  · norm_num
  · split <;> norm_num

private theorem signRate_mono (k : Fin 4) : Monotone (signRate k) := by
  intro i j h
  by_cases hj : j < k
  · have hi := lt_of_le_of_lt h hj
    simp [signRate, hi, hj]
  by_cases hi : k < i
  · have hj' := lt_of_lt_of_le hi h
    simp [signRate, hi, hj, hj', not_lt_of_ge hi.le]
  have hs₁ : signRate k i ≤ 0 := by
    simp only [signRate, hi, ite_false]
    split <;> norm_num
  have hs₂ : 0 ≤ signRate k j := by
    simp only [signRate, hj, ite_false]
    split <;> norm_num
  exact hs₁.trans hs₂

def signedMass (p : Fin 4 → ℝ) (k : Fin 4) : ℝ := ∑ j, signRate k j * p j

def axisRate (p : Fin 4 → ℝ) (k i : Fin 4) : ℝ :=
  signRate k i - if i = k then signedMass p k / p k else 0

private theorem sum_other_mass (p : Fin 4 → ℝ) (hs : ∑ i, p i = 1) (k : Fin 4) :
    (∑ j, if j = k then 0 else p j) = 1 - p k := by
  have he (j : Fin 4) : (if j = k then 0 else p j) = p j - (if j = k then p j else 0) := by
    by_cases h : j = k <;> simp [h]
  simp_rw [he, Finset.sum_sub_distrib, hs]
  simp

private theorem abs_signedMass_le (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (k : Fin 4) : |signedMass p k| ≤ 1 - p k := by
  rw [← sum_other_mass p hs k]
  calc
    |signedMass p k| ≤ ∑ i, |signRate k i * p i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if i = k then 0 else p i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = k
      · subst i
        simp [signRate]
      · rw [ite_eq_right h, abs_mul, abs_of_nonneg (hp i)]
        exact mul_le_of_le_one_left (hp i) (signRate_abs_le_one k i)

theorem axisRate_anchor_abs_lt_one (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (k : Fin 4) (hk : 1 / 2 < p k) :
    |axisRate p k k| < 1 := by
  have hpos : 0 < p k := by linarith only [hk]
  simp only [axisRate, signRate, lt_self_iff_false, ite_false, ite_true,
    zero_sub, abs_neg, abs_div, abs_of_pos hpos]
  apply (div_lt_one₀ hpos).2
  exact (abs_signedMass_le p hp hs k).trans_lt (by linarith only [hk])

theorem axisRate_weighted_sum (p : Fin 4 → ℝ) (k : Fin 4) (hk : p k ≠ 0) :
    (∑ i, axisRate p k i * p i) = 0 := by
  unfold axisRate
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have he (i : Fin 4) :
      (if i = k then signedMass p k / p k else 0) * p i =
        if i = k then signedMass p k else 0 := by
    by_cases hi : i = k
    · subst i
      simp [div_mul_cancel₀ _ hk]
    · simp [hi]
  simp_rw [he]
  change signedMass p k - (∑ i : Fin 4, if i = k then signedMass p k else 0) = 0
  simp

theorem axisRate_mono (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (k : Fin 4) (hk : 1 / 2 < p k) : Monotone (axisRate p k) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  by_cases hi : i = k
  · subst i
    have hj : j ≠ k := (ne_of_lt hij).symm
    have he : axisRate p k j = 1 := by
      simp [axisRate, signRate, hj, hij, not_lt_of_ge hij.le]
    rw [he]
    exact (abs_lt.1 (axisRate_anchor_abs_lt_one p hp hs k hk)).2.le
  by_cases hj : j = k
  · subst j
    have he : axisRate p k i = -1 := by simp [axisRate, signRate, hi, hij]
    rw [he]
    exact (abs_lt.1 (axisRate_anchor_abs_lt_one p hp hs k hk)).1.le
  simpa [axisRate, hi, hj] using signRate_mono k hij.le

private theorem other_mass_small (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {k j : Fin 4} (hk : 100 / 101 < p k) (hj : j ≠ k) :
    p j ≤ 100 / 101 := by
  have hpair : p j + p k ≤ ∑ a, p a := by
    rw [← Finset.sum_pair hj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ ↦ hp a)
  linarith only [hpair, hs, hk]

def patchedRate (p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (1 - ∑ k, axisCutoff (p k)) * i.val +
    ∑ k, axisCutoff (p k) * axisRate p k i

theorem patchedRate_outside (p : Fin 4 → ℝ) (h : ∀ k, p k ≤ 100 / 101) (i : Fin 4) :
    patchedRate p i = (i.val : ℝ) := by
  simp [patchedRate, axisCutoff_zero (h _)]

theorem patchedRate_near_axis (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {k : Fin 4} (hk : 201 / 202 ≤ p k) (i : Fin 4) : patchedRate p i = axisRate p k i := by
  have h₁ : axisCutoff (p k) = 1 := axisCutoff_one hk
  have hz (j : Fin 4) (hj : j ≠ k) : axisCutoff (p j) = 0 :=
    axisCutoff_zero (other_mass_small p hp hs (by linarith only [hk]) hj)
  have hsum : ∑ j, axisCutoff (p j) = 1 :=
    (Finset.sum_eq_single k (fun j _ hj ↦ hz j hj) (by simp)).trans h₁
  unfold patchedRate
  rw [hsum, sub_self, zero_mul, zero_add, Finset.sum_eq_single k]
  · rw [h₁, one_mul]
  · intro j _ hj
    rw [hz j hj, zero_mul]
  · simp

private theorem sum_cutoff_le_one (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : (∑ k, axisCutoff (p k)) ≤ 1 := by
  by_cases H : ∃ k : Fin 4, 100 / 101 < p k
  · obtain ⟨k, hk⟩ := H
    rw [Finset.sum_eq_single k]
    · exact axisCutoff_le_one _
    · intro j _ hj
      exact axisCutoff_zero (other_mass_small p hp hs hk hj)
    · simp
  · have hz (k : Fin 4) : axisCutoff (p k) = 0 :=
      axisCutoff_zero (le_of_not_gt (fun h ↦ H ⟨k, h⟩))
    simp [hz]

/-- The rates are ordered everywhere on the projective mass simplex. -/
theorem patchedRate_mono (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    Monotone (patchedRate p) := by
  intro i j hij
  unfold patchedRate
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (sub_nonneg.2 (sum_cutoff_le_one p hp hs))
  · apply Finset.sum_le_sum
    intro k _
    by_cases hk : p k ≤ 100 / 101
    · simp [axisCutoff_zero hk]
    · exact mul_le_mul_of_nonneg_left
        (axisRate_mono p hp hs k (by linarith only [lt_of_not_ge hk]) hij) (axisCutoff_nonneg _)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
