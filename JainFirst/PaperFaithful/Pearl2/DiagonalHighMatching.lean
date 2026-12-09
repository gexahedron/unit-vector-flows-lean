module

public import JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveFlow
public import JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveFlow

/-!
# Exact matching of the two physical endpoint curves under the diagonal action

This computes the actual projective matching problem for the explicitly
defined flow. Identifying an adapted field's flow with this action on the
relevant segments is a separate geometric step.
-/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def lowerSlope (i : Fin 3) : ℝ := (axisA i + axisB i) / axisA i
def upperSlope (j : Fin 3) : ℝ := (axisB j - 2 * axisA j) / axisB j

private theorem lower_pivot_two (i : Fin 3) (r : ℝ) :
    lowerPoint i r ∈ affineOpen 2 ↔ axisA i ≠ 0 := by
  rw [lowerPoint, mk_mem_affineOpen_iff, lowerVector_coords]
  rfl

private theorem upper_pivot_two (j : Fin 3) (s : ℝ) : upperPoint j s ∈ affineOpen 2 := by
  rw [upperPoint, mk_mem_affineOpen_iff, upperVector_coords]
  exact axisB_ne_zero j

private theorem lower_chart (i : Fin 3) (r : ℝ) :
    affineChart (2 : Fin 4) (lowerPoint i r) =
      ![r / axisA i, lowerSlope i, axisB i / axisA i] := by
  ext k
  fin_cases k <;> simp [lowerPoint, affineChart_mk, lowerVector_coords, Fin.succAbove, lowerSlope]

private theorem upper_chart (j : Fin 3) (s : ℝ) :
    affineChart (2 : Fin 4) (upperPoint j s) =
      ![-1, upperSlope j, (s - axisA j) / axisB j] := by
  ext k
  fin_cases k <;>
    simp [upperPoint, affineChart_mk, upperVector_coords, Fin.succAbove, upperSlope,
      axisB_ne_zero]

theorem diagonal_matching_matrix_iff (i j : Fin 3) (hi : axisA i ≠ 0) (r s T : ℝ) :
    diagonalFlow T (lowerPoint i r) = upperPoint j s ↔
      Real.exp (2 * T) * (r / axisA i) = -1 ∧
      Real.exp T * lowerSlope i = upperSlope j ∧
      Real.exp (-T) * (axisB i / axisA i) = (s - axisA j) / axisB j := by
  have hPivot : diagonalFlow T (lowerPoint i r) ∈ affineOpen 2 :=
    (diagonalAction_affineOpen 2 T _).2 ((lower_pivot_two i r).2 hi)
  have he (k : Fin 3) :
      affineChart (2 : Fin 4) (diagonalFlow T (lowerPoint i r)) k =
        Real.exp ((weight (2 : Fin 4) - weight ((2 : Fin 4).succAbove k)) * T) *
          ![r / axisA i, lowerSlope i, axisB i / axisA i] k := by
    rw [diagonalFlow_chart, lower_chart]
  constructor
  · intro h
    have hc := congrArg (affineChart (2 : Fin 4)) h
    rw [upper_chart] at hc
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun hc (0 : Fin 3)
      rw [he] at h0
      norm_num [weight, Fin.succAbove] at h0
      exact h0
    · have h1 := congrFun hc (1 : Fin 3)
      rw [he] at h1
      norm_num [weight, Fin.succAbove] at h1
      exact h1
    · have h2 := congrFun hc (2 : Fin 3)
      rw [he] at h2
      norm_num [weight, Fin.succAbove] at h2
      simpa only [neg_one_mul] using h2
  · rintro ⟨h0, h1, h2⟩
    have hc : affineChart (2 : Fin 4) (diagonalFlow T (lowerPoint i r)) =
        affineChart (2 : Fin 4) (upperPoint j s) := by
      rw [upper_chart]
      ext k
      rw [he]
      fin_cases k <;> norm_num [weight, Fin.succAbove] <;>
        first | exact h0 | exact h1 | simpa only [neg_one_mul] using h2
    rw [← (affineChart (K := ℝ) (2 : Fin 4)).left_inv (by rwa [affineChart_source] : 
      diagonalFlow T (lowerPoint i r) ∈ (affineChart (K := ℝ) 2).source),
      hc, (affineChart (K := ℝ) (2 : Fin 4)).left_inv (by
        simpa only [affineChart_source] using upper_pivot_two j s)]

/-- Matching with the original positive physical time and the two source phases. -/
structure Match (i j : Fin 3) where
  lowerPhase : ℝ
  upperPhase : ℝ
  duration : Ioi (0 : ℝ)
  attachment : diagonalFlow duration.val (lowerPoint i lowerPhase) = upperPoint j upperPhase

theorem Match.axisA_ne_zero {i j : Fin 3} (a : Match i j) : axisA i ≠ 0 := by
  apply (lower_pivot_two i a.lowerPhase).1
  apply (diagonalAction_affineOpen 2 a.duration.val _).1
  rw [show diagonalAction a.duration.val (lowerPoint i a.lowerPhase) =
    upperPoint j a.upperPhase from a.attachment]
  exact upper_pivot_two j a.upperPhase

def matchingTime (i j : Fin 3) : ℝ := Real.log (upperSlope j / lowerSlope i)

def lowerPhaseCandidate (i j : Fin 3) : ℝ :=
  -axisA i * Real.exp (-(2 * matchingTime i j))

def upperPhaseCandidate (i j : Fin 3) : ℝ :=
  axisA j + axisB j * (Real.exp (-matchingTime i j) * (axisB i / axisA i))

theorem Match.exp_duration {i j : Fin 3} (a : Match i j) (hi : lowerSlope i ≠ 0) :
    Real.exp a.duration.val = upperSlope j / lowerSlope i :=
  (eq_div_iff hi).2 ((diagonal_matching_matrix_iff i j a.axisA_ne_zero _ _ _).1 a.attachment).2.1

theorem Match.parameters {i j : Fin 3} (a : Match i j) (hi : lowerSlope i ≠ 0) :
    a.duration.val = matchingTime i j ∧
      a.lowerPhase = lowerPhaseCandidate i j ∧ a.upperPhase = upperPhaseCandidate i j := by
  have ht : a.duration.val = matchingTime i j := by
    rw [matchingTime, ← a.exp_duration hi, Real.log_exp]
  obtain ⟨h0, _, h2⟩ := (diagonal_matching_matrix_iff i j a.axisA_ne_zero _ _ _).1 a.attachment
  rw [ht] at h0 h2
  have hR : a.lowerPhase / axisA i = -1 / Real.exp (2 * matchingTime i j) :=
    (eq_div_iff (Real.exp_ne_zero _)).2 (by linarith only [h0])
  have hb := (div_eq_iff a.axisA_ne_zero).1 hR
  have hs := (div_eq_iff (axisB_ne_zero j)).1 h2.symm
  refine ⟨ht, ?_, ?_⟩
  · rw [lowerPhaseCandidate, hb, Real.exp_neg]
    ring
  · unfold upperPhaseCandidate
    linarith only [hs]

theorem Match.slope_gt_lower {i j : Fin 3} (a : Match i j) (hi : 0 < lowerSlope i) :
    lowerSlope i < upperSlope j := by
  have hr := ((diagonal_matching_matrix_iff i j a.axisA_ne_zero _ _ _).1 a.attachment).2.1
  have ht : 1 < Real.exp a.duration.val := by
    have hd : 0 < a.duration.val := a.duration.property
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hd
  rw [← hr]
  exact lt_mul_of_one_lt_left hi ht

def matchingOfSlopes (i j : Fin 3) (hi : axisA i ≠ 0) (hlow : 0 < lowerSlope i)
    (h : lowerSlope i < upperSlope j) : Match i j := by
  have hrat : 1 < upperSlope j / lowerSlope i :=
    (lt_div_iff₀ hlow).2 (by simpa using h)
  have hT : 0 < matchingTime i j := Real.log_pos hrat
  have heq : diagonalFlow (matchingTime i j) (lowerPoint i (lowerPhaseCandidate i j)) =
      upperPoint j (upperPhaseCandidate i j) := by
    apply (diagonal_matching_matrix_iff i j hi _ _ _).2
    refine ⟨?_, ?_, ?_⟩
    · unfold lowerPhaseCandidate
      have he : -axisA i * Real.exp (-(2 * matchingTime i j)) / axisA i =
          -Real.exp (-(2 * matchingTime i j)) := by field_simp [hi]
      rw [he, mul_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [matchingTime, Real.exp_log (zero_lt_one.trans hrat), div_mul_cancel₀ _ hlow.ne']
    · unfold upperPhaseCandidate
      field_simp [axisB_ne_zero j, hi]
      ring
  exact ⟨lowerPhaseCandidate i j, upperPhaseCandidate i j, ⟨matchingTime i j, hT⟩, heq⟩

theorem Match.subsingleton_of_slope {i j : Fin 3} (h : lowerSlope i ≠ 0) :
    Subsingleton (Match i j) := by
  constructor
  intro a b
  obtain ⟨haT, haR, haS⟩ := a.parameters h
  obtain ⟨hbT, hbR, hbS⟩ := b.parameters h
  have hT : a.duration = b.duration := Subtype.ext (haT.trans hbT.symm)
  have hR := haR.trans hbR.symm
  have hS := haS.trans hbS.symm
  cases a
  cases b
  cases hR
  cases hS
  cases hT
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
