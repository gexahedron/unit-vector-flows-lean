module

public import JainFirst.CornerRadialHardy
public import JainFirst.PuncturedDiscBounds
public import JainFirst.DiscSobolev
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The common fourth-power Hardy bound for the actual finite marked set. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ι : Type} [Fintype ι] [Nonempty ι]

/-- Division by distance to the nearest actual mark is bounded by the ordinary
disc derivative on smooth fields with all the point-zero conditions. -/
theorem eLpNorm_markedDiscDistance_div_le (a : ι → Circle) {f : ℂ → E}
    (hf : ContDiff ℝ 1 f) (hfa : ∀ i, f (a i : ℂ) = 0) :
    eLpNorm (fun z ↦ ‖f z‖ / markedDiscDistance a z) 4 DiscSobolev.discMeasure ≤
      ((Fintype.card ι : ℝ≥0∞) * 2) * eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 DiscSobolev.discMeasure := by
  classical
  let μ := DiscSobolev.discMeasure
  let g (i : ι) (z : ℂ) := ‖f z‖ / ‖z - (a i : ℂ)‖
  have hHardy (i : ι) :
      eLpNorm (g i) 4 μ ≤ 2 * eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 μ := by
    have h := eLpNorm_cornerRadial_div_le (isClosed_closedBall : IsClosed (closedBall (0 : ℂ) 1)).measurableSet
      (convex_closedBall (0 : ℂ) 1) (show (a i : ℂ) ∈ closedBall (0 : ℂ) 1 by simp) hf (hfa i)
    rw [Measure.restrict_closedBall_eq_restrict_ball] at h
    exact h
  have hPoint (z : ℂ) : ‖f z‖ / markedDiscDistance a z ≤ ∑ i, g i z := by
    rw [div_eq_mul_inv, show (∑ i, g i z) = ‖f z‖ * ∑ i, ‖z - (a i : ℂ)‖⁻¹ by
      simp only [g, div_eq_mul_inv, Finset.mul_sum]]
    exact mul_le_mul_of_nonneg_left (inv_markedDiscDistance_le_sum a z) (norm_nonneg _)
  have hNN (z : ℂ) : 0 ≤ ‖f z‖ / markedDiscDistance a z := by
    obtain ⟨i, hi⟩ := exists_eq_markedDiscDistance a z
    rw [hi]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgNon (i : ι) (z : ℂ) : 0 ≤ g i z := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hFn : (fun z ↦ ∑ i, g i z) = ∑ i, g i := by
    funext z
    rw [Finset.sum_apply]
  calc
    _ ≤ eLpNorm (fun z ↦ ∑ i, g i z) 4 μ := by
      apply eLpNorm_mono_ae
        (hf.continuous.norm.measurable.div (continuous_markedDiscDistance a).measurable).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun z ↦ by
        change ‖‖f z‖ / markedDiscDistance a z‖ ≤ ‖∑ i, g i z‖
        rw [Real.norm_of_nonneg (hNN z), Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hgNon i z)]
        exact hPoint z
    _ ≤ ∑ i, eLpNorm (g i) 4 μ := by
      rw [hFn]
      exact eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _i : ι, 2 * eLpNorm (fun z ↦ ‖fderiv ℝ f z‖) 4 μ :=
      Finset.sum_le_sum fun i _ ↦ hHardy i
    _ = _ := by simp [nsmul_eq_mul, mul_assoc, μ]

end JainFirst.CornerCap
