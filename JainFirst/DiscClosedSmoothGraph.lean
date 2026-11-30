module

public import JainFirst.DiscSobolev
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Complex.Wirtinger.Weak

/-! Closed-disc smooth representatives in the literal weak graph. -/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem uniqueDiffOn_closedUnitDisc : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

/-- Smoothness within the closed unit disc gives the actual ordinary Sobolev graph
with the ordinary interior derivative. -/
theorem exists_of_contDiffOn_closedDisc {f : ℂ → E} (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) :
    ∃ u : DiscW1p E p, valueL u =ᵐ[discMeasure] f ∧
      derivativeL u =ᵐ[discMeasure] fderiv ℝ f := by
  have hK := isCompact_closedBall (0 : ℂ) 1
  have hMeas := disc.isOpen.measurableSet
  have hdf := hf.continuousOn_fderivWithin uniqueDiffOn_closedUnitDisc le_rfl
  have hdc : MemLp (fderivWithin ℝ f (closedBall (0 : ℂ) 1)) p discMeasure :=
    hdf.memLp_restrict_of_subset_isCompact hK hMeas ball_subset_closedBall _
  have hEq : (fderivWithin ℝ f (closedBall (0 : ℂ) 1)) =ᵐ[discMeasure] fderiv ℝ f := by
    filter_upwards [ae_restrict_mem hMeas] with z hz
    exact fderivWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  exact exists_of_hasWeakFDerivOn
    (hf.continuousOn.memLp_restrict_of_subset_isCompact hK hMeas ball_subset_closedBall _)
    (hdc.ae_eq hEq)
    (hf.mono (show (disc : Set ℂ) ⊆ closedBall 0 1 from ball_subset_closedBall)).hasWeakFDerivOn_fderiv

end JainFirst.DiscSobolev
