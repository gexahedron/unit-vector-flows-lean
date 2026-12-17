module

public import JainFirst.PaperFaithful.Pearl2.DiscStrongSobolevLimit
import all JainFirst.DiscSobolev

/-!
# Classical jets of a smooth continuous representative

A continuous representative of a completed weak disc state determines
the actual a.e. derivative whenever it agrees on the closed disc with
a smooth function. No additional compatibility of the weak derivative
is assumed.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual weak differential is the literal closed-disc first derivative
on any completed state whose whole continuous representative is smooth. -/
theorem derivativeL_eq_of_smooth_representative (hq : 2 < q) (u : DiscW1p E q) (f : ℂ → E)
    (hf : ContDiffOn ℝ 1 f (closedBall (0 : ℂ) 1))
    (hval : ∀ z : closedBall (0 : ℂ) 1, representativeL hq u z = f z) :
    derivativeL u =ᵐ[discMeasure] fderivWithin ℝ f (closedBall (0 : ℂ) 1) := by
  obtain ⟨v, hv, hd⟩ := exists_of_contDiffOn_closedDisc (p := (q : ℝ≥0∞)) hf
  have huv : u = v := by
    apply valueL_injective
    apply Lp.ext
    filter_upwards [representativeL_ae hq u, hv, ae_restrict_mem disc.isOpen.measurableSet] with z hz hV hOpen
    let x : closedBall (0 : ℂ) 1 := ⟨z, ball_subset_closedBall hOpen⟩
    exact (hz hOpen).symm.trans ((hval x).trans hV.symm)
  exact huv.symm ▸ hd

end JainFirst.DiscSobolev
