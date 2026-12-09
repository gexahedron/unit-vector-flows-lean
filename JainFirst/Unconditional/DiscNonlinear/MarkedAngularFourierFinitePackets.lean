module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-! Two parts of the nonconstant-mode sample bound on the reflected neck.
Both use normalized angular Haar measure. Neither lemma asserts that a
physical field already has real traces in a fixed frame. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

variable {T : ℝ} [Fact (0 < T)]

/-- Finite one-sided Fourier packet, with the geometric loss independent of
its size. For the future or past part take r = exp (-s), s > 0, and let e
enumerate +1,+2,... or -1,-2,..., respectively. -/
theorem markedAngular_finite_oneSided_packet
    (g : Lp ℂ 2 (@AddCircle.haarAddCircle T _))
    (e : ℕ ↪ ℤ) (F : Finset ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ n ∈ F, r ^ (n + 1) * ‖fourierCoeff g (e n)‖) ^ 2 ≤
      (r ^ 2 * (1 - r ^ 2)⁻¹) *
        ∫ θ : AddCircle T, ‖g θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
  classical
  have hr₂ : r ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1 + r by linarith)]
  have hgs : HasSum (fun n : ℕ => (r ^ (n + 1)) ^ 2) (r ^ 2 * (1 - r ^ 2)⁻¹) := by
    have hfun : (fun n : ℕ => (r ^ (n + 1)) ^ 2) = fun n : ℕ => r ^ 2 * (r ^ 2) ^ n := by
      funext n
      calc
        (r ^ (n + 1)) ^ 2 = (r * r ^ n) ^ 2 := congrArg (fun u : ℝ => u ^ 2) (pow_succ' r n)
        _ = r ^ 2 * (r ^ n) ^ 2 := mul_pow r (r ^ n) 2
        _ = r ^ 2 * r ^ (n * 2) := congrArg (fun u : ℝ => r ^ 2 * u) (pow_mul r n 2).symm
        _ = r ^ 2 * r ^ (2 * n) := congrArg (fun j : ℕ => r ^ 2 * r ^ j) (Nat.mul_comm n 2)
        _ = r ^ 2 * (r ^ 2) ^ n := congrArg (fun u : ℝ => r ^ 2 * u) (pow_mul r 2 n)
    rw [hfun]
    exact (hasSum_geometric_of_lt_one (sq_nonneg r) hr₂).mul_left (r ^ 2)
  have hG := sum_le_hasSum F (fun n _ => sq_nonneg (r ^ (n + 1))) hgs
  have hP := hasSum_sq_fourierCoeff g
  have hB := sum_le_hasSum (F.map e)
    (fun n _ => sq_nonneg ‖fourierCoeff g n‖) hP
  rw [Finset.sum_map] at hB
  have hA0 : 0 ≤ r ^ 2 * (1 - r ^ 2)⁻¹ :=
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hr₂.le))
  exact (Finset.sum_mul_sq_le_sq_mul_sq F (fun n => r ^ (n + 1))
    (fun n => ‖fourierCoeff g (e n)‖)).trans
      (mul_le_mul hG hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA0)

/-- If integrating the two finite packets gives one bound for every
finite coefficient sum of the actual continuous central slice, the bound
holds at every angular sample. No assumed summability or derivative at
the chosen angular point. The zero coefficient vanishes for the actual
complement and can therefore be included in the caller's finite sets. -/
theorem markedAngular_sample_of_finiteCoefficientBound
    (f : C(AddCircle T, ℂ)) {B : ℝ}
    (hB : ∀ F : Finset ℤ, ∑ k ∈ F, ‖fourierCoeff f k‖ ≤ B)
    (θ : AddCircle T) : ‖f θ‖ ≤ B := by
  have ha := summable_of_sum_le (fun k => norm_nonneg (fourierCoeff f k)) hB
  have hpoint := has_pointwise_sum_fourier_series_of_summable (f := f) ha.of_norm θ
  have ht := hpoint.norm_le_of_bounded ha.hasSum (fun k => by
    rw [norm_smul]
    have hu : ‖fourier k θ‖ = 1 := Circle.norm_coe _
    simp)
  exact ht.trans (Real.tsum_le_of_sum_le (fun k => norm_nonneg (fourierCoeff f k)) hB)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_finite_oneSided_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_finite_oneSided_packet

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_sample_of_finiteCoefficientBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedAngular_sample_of_finiteCoefficientBound
