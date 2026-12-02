module

public import JainFirst.Pairwise.EdgeShear
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Uniform positive-height perturbations

The compactness argument used to straighten the outgoing reduced arc. A
nonnegative height velocity can be made strictly positive by any sufficiently
small positive perturbation whose velocity is positive on its zero set.
-/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.EdgeShear

open Set
open scoped ContDiff

/-- Compactness makes a pointwise positive first-order correction uniform.
No positive lower bound for `A` away from its zero set is assumed. -/
theorem exists_small_positive_perturbation {K : Set ℝ} (hK : IsCompact K)
    {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (h₀ : ∀ u ∈ K, 0 ≤ A u)
    (hpositive : ∀ u ∈ K, A u = 0 → 0 < B u) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ u ∈ K, 0 < A u + ε * B u := by
  let S : Set ℝ := K ∩ {u | B u ≤ 0}
  have hS : IsCompact S := hK.inter_right (isClosed_le hB continuous_const)
  have hAS : ∀ u ∈ S, 0 < A u := by
    intro u hu
    refine lt_of_le_of_ne (h₀ u hu.1) ?_
    intro he
    exact (not_lt_of_ge hu.2) (hpositive u hu.1 he.symm)
  obtain ⟨m, hm, hmin⟩ := hS.exists_forall_le' hA.continuousOn hAS
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
  refine ⟨m / (|M| + 1), div_pos hm (by positivity), ?_⟩
  intro ε hε hsmall u hu
  by_cases hBu : 0 < B u
  · exact add_pos_of_nonneg_of_pos (h₀ u hu) (mul_pos hε hBu)
  · have hminu : m ≤ A u := hmin u ⟨hu, le_of_not_gt hBu⟩
    have hbound : |B u| ≤ |M| := by
      simpa only [Real.norm_eq_abs] using (hM u hu).trans (le_abs_self M)
    have hsmall' : ε * (|M| + 1) < m :=
      (lt_div_iff₀ (by positivity : 0 < |M| + 1)).mp hsmall
    have hlower : 0 ≤ ε * (B u + |M|) :=
      mul_nonneg hε.le (by linarith [(abs_le.mp hbound).1])
    nlinarith

/-- The derivative of the angular displacement is globally continuous. -/
theorem continuous_deriv_shift {a : ℝ} (ha : 1 < a) : Continuous (deriv (shift a)) := by
  have he : deriv (shift a) = fun x ↦
      2 * (1 - a * Real.cos (2 * x)) / (a - Real.cos (2 * x)) ^ 2 :=
    funext fun x ↦ (shift_hasDerivAt ha x).deriv
  rw [he]
  fun_prop (disch :=
    intro x
    exact pow_ne_zero 2 (sub_pos.mpr ((Real.cos_le_one _).trans_lt ha)).ne')

/-- The angular height displacement is smooth on the whole real line. -/
theorem contDiff_shift {a : ℝ} (ha : 1 < a) : ContDiff ℝ ∞ (shift a) := by
  unfold shift
  fun_prop (disch :=
    intro x
    exact (sub_pos.mpr ((Real.cos_le_one _).trans_lt ha)).ne')

end JainFirst.Pairwise.EdgeShear
