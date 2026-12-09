module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlowCoordinates
public import JainFirst.PaperFaithful.Pearl2.DiagonalHighCorridor
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighCorridor
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighMatching
import Mathlib.Topology.Order.IntermediateValue

/-! All actual high matches of the adapted field avoid every patch. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

/-- Actual finite positive-time matching of the two physical endpoint curves
using the chosen complete adapted flow. -/
structure AdaptiveMatch (i j : Fin 3) where
  lowerPhase : ℝ
  upperPhase : ℝ
  duration : Ioi (0 : ℝ)
  attachment : adaptiveFlow duration.val (lowerPoint i lowerPhase) = upperPoint j upperPhase

theorem AdaptiveMatch.axisA_ne_zero {i j : Fin 3} (a : AdaptiveMatch i j) : axisA i ≠ 0 := by
  apply (lower_pivot_two i a.lowerPhase).1
  apply (adaptiveFlow_affineOpen 2 _ a.duration.val).1
  rw [a.attachment]
  exact upper_pivot_two j a.upperPhase

/-- Exhaustion of the corridor using order of the actual rates, the endpoint
ratios and continuity of the physical trajectory. -/
theorem AdaptiveMatch.path_corridor {i j : Fin 3} (a : AdaptiveMatch i j)
    {t : ℝ} (ht : t ∈ Icc 0 a.duration.val) :
    HighCorridor (adaptiveFlow t (lowerPoint i a.lowerPhase)) := by
  let q := lowerPoint i a.lowerPhase
  let f (k : Fin 3) (u : ℝ) := affineChart (2 : Fin 4) (adaptiveFlow u q) k
  have hq : q ∈ affineOpen 2 := (lower_pivot_two i _).2 a.axisA_ne_zero
  have h0 : affineChart (2 : Fin 4) q = ![a.lowerPhase / axisA i, lowerSlope i, axisB i / axisA i] :=
    lower_chart i _
  have hT : affineChart (2 : Fin 4) (adaptiveFlow a.duration.val q) =
      ![-1, upperSlope j, (a.upperPhase - axisA j) / axisB j] := by
    rw [show adaptiveFlow a.duration.val q = upperPoint j a.upperPhase from a.attachment, upper_chart]
  have h1₀ : f 1 0 = lowerSlope i := by
    simpa [f, Flow.map_zero_apply] using congrFun h0 (1 : Fin 3)
  have h1T : f 1 a.duration.val = upperSlope j := by
    simpa only [f, Matrix.cons_val_one, Matrix.cons_val_zero] using congrFun hT (1 : Fin 3)
  have h0T : f 0 a.duration.val = -1 := by
    simpa only [f, Matrix.cons_val_zero] using congrFun hT (0 : Fin 3)
  have h3₀ : f 2 0 = axisB i / axisA i := by
    simpa [f, Flow.map_zero_apply] using congrFun h0 (2 : Fin 3)
  have hm0 : Monotone (fun s ↦ (f 0 s) ^ 2) := adaptiveFlow_square_mono 2 q hq 0 (by decide)
  have hm1 : Monotone (fun s ↦ (f 1 s) ^ 2) := adaptiveFlow_square_mono 2 q hq 1 (by decide)
  have hm3 : Antitone (fun s ↦ (f 2 s) ^ 2) := adaptiveFlow_square_anti 2 q hq 2 (by decide)
  have hlow := lowerSlope_ge_third i a.axisA_ne_zero
  have hpos (u : ℝ) (hu : 0 ≤ u) : 0 < f 1 u := by
    by_contra h
    have hc : Continuous (f 1) := continuous_iff_continuousAt.2 fun s ↦
      (adaptiveFlow_affine_hasDerivAt 2 q hq s 1).continuousAt
    have hI : (0 : ℝ) ∈ Icc (f 1 u) (f 1 0) :=
      ⟨le_of_not_gt h, by rw [h1₀]; linarith only [hlow]⟩
    obtain ⟨v, hv, hzero⟩ := intermediate_value_Icc' hu hc.continuousOn hI
    have hle := hm1 hv.1
    change (f 1 0) ^ 2 ≤ (f 1 v) ^ 2 at hle
    rw [h1₀, hzero] at hle
    nlinarith only [hle, sq_pos_of_pos (by linarith only [hlow] : 0 < lowerSlope i)]
  refine ⟨(adaptiveFlow_affineOpen 2 q t).2 hq, ?_, ?_, ?_, ?_⟩
  · have he := sq_le_sq.1 (hm0 ht.2)
    simpa only [f, h0T, abs_neg, abs_one] using he
  · have he := sq_le_sq.1 (hm1 ht.1)
    change |f 1 0| ≤ |f 1 t| at he
    rw [abs_of_pos (hpos 0 le_rfl), abs_of_pos (hpos t ht.1), h1₀] at he
    exact hlow.trans he
  · have he := sq_le_sq.1 (hm1 ht.2)
    change |f 1 t| ≤ |f 1 a.duration.val| at he
    rw [abs_of_pos (hpos t ht.1), abs_of_pos (hpos _ a.duration.property.le), h1T] at he
    exact he.trans (upperSlope_le_five j)
  · have he := sq_le_sq.1 (hm3 ht.1)
    change |f 2 t| ≤ |f 2 0| at he
    rw [h3₀] at he
    exact he.trans (lower_abs_high_ratio_le_one i a.axisA_ne_zero)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
