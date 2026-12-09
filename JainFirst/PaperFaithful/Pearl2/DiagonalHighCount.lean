module

public import JainFirst.PaperFaithful.Pearl2.DiagonalHighMatching
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighMatching
import all JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscSupport
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames

/-! The exact three positive-time matches under the explicit diagonal action. -/

public noncomputable section

open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem lowerSlope_one : lowerSlope 1 = 1 - (Real.sqrt 3)⁻¹ := by
  change (Real.sqrt 3 / 2 + -(1 / 2)) / (Real.sqrt 3 / 2) = 1 - (Real.sqrt 3)⁻¹
  field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']
  ring

private theorem lowerSlope_two : lowerSlope 2 = 1 + (Real.sqrt 3)⁻¹ := by
  change (-(Real.sqrt 3 / 2) + -(1 / 2)) / (-(Real.sqrt 3 / 2)) = 1 + (Real.sqrt 3)⁻¹
  field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']
  ring

private theorem upperSlope_zero : upperSlope 0 = 1 := by
  change (1 - 2 * (0 : ℝ)) / 1 = 1
  norm_num

private theorem upperSlope_one : upperSlope 1 = 1 + 2 * Real.sqrt 3 := by
  change (-(1 / 2) - 2 * (Real.sqrt 3 / 2)) / (-(1 / 2)) = 1 + 2 * Real.sqrt 3
  ring

private theorem upperSlope_two : upperSlope 2 = 1 - 2 * Real.sqrt 3 := by
  change (-(1 / 2) - 2 * -(Real.sqrt 3 / 2)) / (-(1 / 2)) = 1 - 2 * Real.sqrt 3
  ring

private theorem axisA_ne_zero_iff (i : Fin 3) : axisA i ≠ 0 ↔ i ≠ 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with (rfl | rfl | rfl)
  · change (0 : ℝ) ≠ 0 ↔ (0 : Fin 3) ≠ 0
    simp
  · refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
    change Real.sqrt 3 / 2 ≠ 0
    positivity
  · refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
    change -(Real.sqrt 3 / 2) ≠ 0
    exact neg_ne_zero.2 (by positivity)

private theorem inv_sqrt_three_lt_one : (Real.sqrt 3)⁻¹ < 1 :=
  (inv_lt_one₀ (by positivity)).2 sqrt_three_gt_one

private theorem lowerSlope_pos (i : Fin 3) (h : axisA i ≠ 0) : 0 < lowerSlope i := by
  have hi : i = 1 ∨ i = 2 := by
    have hi := (axisA_ne_zero_iff i).1 h
    omega
  rcases hi with rfl | rfl
  · rw [lowerSlope_one]
    exact sub_pos.2 inv_sqrt_three_lt_one
  · rw [lowerSlope_two]
    positivity

def allowedPair (i j : Fin 3) : Prop :=
  (i = 1 ∧ (j = 0 ∨ j = 1)) ∨ (i = 2 ∧ j = 1)

theorem slope_criterion_iff_pair (i j : Fin 3) :
    (axisA i ≠ 0 ∧ lowerSlope i < upperSlope j) ↔ allowedPair i j := by
  have h01 : lowerSlope 1 < upperSlope 0 := by
    rw [lowerSlope_one, upperSlope_zero]
    exact sub_lt_self _ (by positivity)
  have h11 : lowerSlope 1 < upperSlope 1 := by
    rw [lowerSlope_one, upperSlope_one]
    linarith only [show 0 < (Real.sqrt 3)⁻¹ by positivity, sqrt_three_gt_one]
  have h21 : lowerSlope 2 < upperSlope 1 := by
    rw [lowerSlope_two, upperSlope_one]
    linarith only [inv_sqrt_three_lt_one, sqrt_three_gt_one]
  have h20 : ¬ lowerSlope 2 < upperSlope 0 := by
    rw [lowerSlope_two, upperSlope_zero]
    exact not_lt_of_ge (by linarith only [show 0 < (Real.sqrt 3)⁻¹ by positivity])
  have h12 : ¬ lowerSlope 1 < upperSlope 2 := by
    rw [lowerSlope_one, upperSlope_two]
    exact not_lt_of_ge (by linarith only [inv_sqrt_three_lt_one, sqrt_three_gt_one])
  have h22 : ¬ lowerSlope 2 < upperSlope 2 := by
    rw [lowerSlope_two, upperSlope_two]
    exact not_lt_of_ge (by linarith only [show 0 < (Real.sqrt 3)⁻¹ by positivity, sqrt_three_gt_one])
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with (rfl | rfl | rfl) <;> rcases hj with (rfl | rfl | rfl) <;>
    norm_num [axisA_ne_zero_iff, allowedPair, h01, h11, h21, h20, h12, h22]

theorem Match.allowedPair {i j : Fin 3} (a : Match i j) : allowedPair i j :=
  (slope_criterion_iff_pair i j).1
    ⟨a.axisA_ne_zero, a.slope_gt_lower (lowerSlope_pos i a.axisA_ne_zero)⟩

private def matchFromAllowed {i j : Fin 3} (h : allowedPair i j) : Match i j :=
  let hs := (slope_criterion_iff_pair i j).2 h
  matchingOfSlopes i j hs.1 (lowerSlope_pos i hs.1) hs.2

instance (i j : Fin 3) : Subsingleton (Match i j) where
  allEq a b := (Match.subsingleton_of_slope (lowerSlope_pos i a.axisA_ne_zero).ne').elim a b

theorem match_card (i j : Fin 3) :
    Nat.card (Match i j) = if allowedPair i j then 1 else 0 := by
  by_cases h : allowedPair i j
  · rw [ite_eq_left h]
    let : Nonempty (Match i j) := ⟨matchFromAllowed h⟩
    exact Nat.card_unique
  · rw [ite_eq_right h]
    let : IsEmpty (Match i j) := ⟨fun a ↦ h a.allowedPair⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem all_diagonal_matches_card :
    Nat.card (Σ i : Fin 3, Σ j : Fin 3, Match i j) = 3 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_sigma, match_card, Fin.sum_univ_three]
  norm_num [allowedPair]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
