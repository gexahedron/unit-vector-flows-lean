module

public import JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells

/-!
# Actual reflection restrictions on top-to-minimum two-disc strings

The first marked disc must have diagonal index one or two, and the
second must have index zero or one. The proof uses signs and coordinate
hyperplanes of the actual fixed Morse flow.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.HighUnary

open Incidence MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Ψ" => rp3SymmetricField_adapted.flow

private theorem not_affineOpen_flow (k : Fin 4) {q : ℙ ℝ (Fin 4 → ℝ)}
    (hq : q ∉ affineOpen k) (t : ℝ) : Ψ t q ∉ affineOpen k :=
  projectiveFlow_not_mem_affineOpen rp3SymmetricField_adapted k
    (rp3SymmetricField_reflection k) (rp3_coordinateLine_critical k) hq t

private theorem affineOpen_flow (k : Fin 4) {q : ℙ ℝ (Fin 4 → ℝ)}
    (hq : q ∈ affineOpen k) (t : ℝ) : Ψ t q ∈ affineOpen k := by
  by_contra ht
  have h := not_affineOpen_flow k ht (-t)
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h
  exact h hq

private def coordinateRatio (q : ℙ ℝ (Fin 4 → ℝ)) : ℝ := affineChart (2 : Fin 4) q (1 : Fin 3)

private theorem coordinateRatio_ne_zero {q : ℙ ℝ (Fin 4 → ℝ)}
    (h₁ : q ∈ affineOpen 1) (h₂ : q ∈ affineOpen 2) : coordinateRatio q ≠ 0 := by
  intro h
  have hn := (affineChart_zero_iff_not_mem_affineOpen 2 h₂ 1).1 h
  exact hn h₁

private theorem coordinateRatio_positive_flow {q : ℙ ℝ (Fin 4 → ℝ)}
    (h₁ : q ∈ affineOpen 1) (h₂ : q ∈ affineOpen 2)
    (hpos : 0 < coordinateRatio q) (T : ℝ) : 0 < coordinateRatio (Ψ T q) := by
  let g (t : ℝ) := coordinateRatio (Ψ t q)
  have hflow : Continuous (fun t : ℝ ↦ Ψ t q) := (Ψ).continuous continuous_id continuous_const
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro t
    have hc : ContinuousAt (affineChart (2 : Fin 4)) (Ψ t q) :=
      (continuousOn_affineChart 2).continuousAt ((isOpen_affineOpen 2).mem_nhds (affineOpen_flow 2 h₂ t))
    have hat : ContinuousAt coordinateRatio (Ψ t q) :=
      (continuous_apply (1 : Fin 3)).continuousAt.comp hc
    exact ContinuousAt.comp (f := fun s : ℝ ↦ Ψ s q) (x := t) hat
      (hflow.continuousAt (x := t))
  have h0 : 0 < g 0 := by simpa only [g, Flow.map_zero_apply] using hpos
  change 0 < g T
  by_contra h
  have hmid : (0 : ℝ) ∈ uIcc (g T) (g 0) := by
    have hle := le_of_not_gt h
    rw [uIcc_of_le (hle.trans h0.le)]
    exact ⟨hle, h0.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hg.continuousOn hmid
  exact coordinateRatio_ne_zero (affineOpen_flow 1 h₁ t) (affineOpen_flow 2 h₂ t) ht

private theorem lower_ratio (i : Fin 3) (r : ℝ) :
    coordinateRatio (lowerPoint i r) = (axisA i + axisB i) / axisA i := by
  simp [coordinateRatio, lowerPoint, affineChart_mk, lowerVector_coords, Fin.succAbove]

private theorem upper_ratio (j : Fin 3) (s : ℝ) :
    coordinateRatio (upperPoint j s) = (axisB j - 2 * axisA j) / axisB j := by
  simp [coordinateRatio, upperPoint, affineChart_mk, upperVector_coords, Fin.succAbove]

private theorem sqrt_three_gt_one : (1 : ℝ) < Real.sqrt 3 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 3
  by_contra h
  nlinarith [sq_nonneg (1 - Real.sqrt 3), le_of_not_gt h]

private theorem lower_ratio_positive (i : Fin 3) (hi : i ≠ 0) (r : ℝ) :
    0 < coordinateRatio (lowerPoint i r) := by
  rw [lower_ratio]
  fin_cases i
  · exact (hi rfl).elim
  · change 0 < (Real.sqrt 3 / 2 + -(1 / 2)) / (Real.sqrt 3 / 2)
    exact div_pos (by linarith [sqrt_three_gt_one]) (by positivity)
  · change 0 < (-(Real.sqrt 3 / 2) + -(1 / 2)) / (-(Real.sqrt 3 / 2))
    exact div_pos_of_neg_of_neg (by linarith [sqrt_three_gt_one]) (by linarith [sqrt_three_gt_one])

private theorem upper_two_ratio_negative (s : ℝ) : coordinateRatio (upperPoint 2 s) < 0 := by
  rw [upper_ratio]
  change (-(1 / 2) - 2 * -(Real.sqrt 3 / 2)) / (-(1 / 2)) < 0
  exact div_neg_of_pos_of_neg (by linarith [sqrt_three_gt_one]) (by norm_num)

/-- The exact ordered class support restriction for every actual two-bead
configuration in the positive top-to-minimum slot. -/
theorem high_two_disc_class_support (a : RoundUnary.String 3 0 1) (ha : a.expectedDimension = 0) :
    ∃ (i j : Fin 3), i ≠ 0 ∧ j ≠ 2 ∧
      (a.disc 0).relClass = trineDiagonalBasis i ∧ (a.disc 1).relClass = trineDiagonalBasis j := by
  obtain ⟨i, j, r, s, hi, hj, he⟩ := high_two_disc_coordinates a ha
  have hUpper : upperPoint j s ∈ affineOpen 2 := by
    rw [upperPoint, mk_mem_affineOpen_iff, upperVector_coords]
    exact axisB_ne_zero j
  have hLower : lowerPoint i r ∈ affineOpen 2 := by
    by_contra hn
    exact (not_affineOpen_flow 2 hn (a.duration 0).val) (he.symm ▸ hUpper)
  have hi0 : i ≠ 0 := by
    intro hz
    subst i
    rw [lowerPoint, mk_mem_affineOpen_iff, lowerVector_coords] at hLower
    exact hLower rfl
  have hLower₁ : lowerPoint i r ∈ affineOpen 1 := by
    rw [lowerPoint, mk_mem_affineOpen_iff, lowerVector_coords]
    exact axisA_add_axisB_ne_zero i
  have hpos := coordinateRatio_positive_flow hLower₁ hLower (lower_ratio_positive i hi0 r) (a.duration 0).val
  rw [he] at hpos
  have hj2 : j ≠ 2 := by
    intro heq
    subst j
    exact (not_lt_of_ge (upper_two_ratio_negative s).le) hpos
  exact ⟨i, j, hi0, hj2, hi, hj⟩

end JainFirst.PaperFaithful.Pearl2.HighUnary
