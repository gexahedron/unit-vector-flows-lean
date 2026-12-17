module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # The angular Hamiltonian on the reduced edge annulus (Lemma 4.4) -/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.EdgeShear

open Real

/-- A periodic Hamiltonian, normalized to vanish on the vertical part of the arc. -/
def potential (a x : ℝ) : ℝ := -(log (a - cos (2 * x)) - log (a - 1)) / 2

/-- Its time-one vertical displacement before scaling by ε. -/
def shift (a x : ℝ) : ℝ := -sin (2 * x) / (a - cos (2 * x))

theorem normalization (a : ℝ) : potential a 0 = 0 ∧ shift a 0 = 0 := by
  simp [potential, shift]

theorem periodic (a x : ℝ) : potential a (x + π) = potential a x ∧
    shift a (x + π) = shift a x := by
  simp [potential, shift, mul_add]

private theorem den_pos {a : ℝ} (ha : 1 < a) (x : ℝ) : 0 < a - cos (2 * x) :=
  sub_pos.mpr ((cos_le_one _).trans_lt ha)

theorem potential_hasDerivAt {a : ℝ} (ha : 1 < a) (x : ℝ) :
    HasDerivAt (potential a) (shift a x) x := by
  have ht := (hasDerivAt_id x).const_mul (2 : ℝ)
  have hc := (Real.hasDerivAt_cos (2 * x)).comp x ht
  have hl := ((hc.const_sub a).log (den_pos ha x).ne')
  convert! (((hl.sub_const (log (a - 1))).neg).div_const 2) using 1
  dsimp [shift, Function.comp_def]
  ring

theorem shift_hasDerivAt {a : ℝ} (ha : 1 < a) (x : ℝ) :
    HasDerivAt (shift a) (2 * (1 - a * cos (2 * x)) / (a - cos (2 * x)) ^ 2) x := by
  have ht := (hasDerivAt_id x).const_mul (2 : ℝ)
  have hc := (Real.hasDerivAt_cos (2 * x)).comp x ht
  have hs := (Real.hasDerivAt_sin (2 * x)).comp x ht
  convert! hs.neg.div (hc.const_sub a) (den_pos ha x).ne' using 1
  dsimp [Function.comp_def]
  apply congrArg (fun z : ℝ ↦ z / (a - cos (2 * x)) ^ 2)
  nlinarith [Real.sin_sq_add_cos_sq (2 * x)]

/-- A single parameter works on any closed angular region with cosine bounded
by c < 1. This includes the whole horizontal portion of the rounded arc. -/
theorem exists_positive_slope {c : ℝ} (hc : c < 1) :
    ∃ a : ℝ, 1 < a ∧ ∀ x, cos (2 * x) ≤ c → 0 < deriv (shift a) x := by
  refine ⟨2 - c, by linarith, fun x hx ↦ ?_⟩
  have ha : 1 < 2 - c := by linarith
  rw [(shift_hasDerivAt ha x).deriv]
  have h : (2 - c) * cos (2 * x) ≤ (2 - c) * c := by gcongr
  have hpos : 0 < 1 - (2 - c) * cos (2 * x) := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hc)]
  exact div_pos (mul_pos (by norm_num) hpos) (sq_pos_of_pos (den_pos ha x))

end JainFirst.Pairwise.EdgeShear
