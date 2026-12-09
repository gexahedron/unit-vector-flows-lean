module

public import JainFirst.Unconditional.ContinuationBreakingIndex.Slice
public import JainFirst.Unconditional.ContinuationBreakingIndex.Estimate
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Quantitative persistence on the original one-phase slice

A small change of the full operator remains invertible on the same
codimension-one kernel.  The bound uses the supplied original slice inverse
and the full operator norm.  It produces full Fredholm index one through
the explicit phase-kernel equivalence, without assuming index stability.
-/

@[expose] public noncomputable section

open Function

namespace JainFirst.Unconditional.ContinuationBreakingIndex

set_option autoImplicit false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restriction to a subspace with its inherited norm does not enlarge
the difference of the original full operators. -/
theorem norm_restriction_sub_le (D L : X →L[ℝ] Y) (K : Submodule ℝ X) :
    ‖D.comp K.subtypeL - L.comp K.subtypeL‖ ≤ ‖D - L‖ := by
  have hEq : D.comp K.subtypeL - L.comp K.subtypeL = (D - L).comp K.subtypeL := by
    ext v
    rfl
  rw [hEq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) K.norm_subtypeL_le)

/-- The actual slice isomorphism persists under a perturbation smaller
than the reciprocal of its supplied inverse bound. -/
theorem slice_isInvertible_of_norm_sub [CompleteSpace X]
    (D L : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ)
    (S : phase.ker ≃L[ℝ] Y) (hS : ∀ v : phase.ker, L v.val = S v)
    {M : ℝ} (hM : ‖S.symm.toContinuousLinearMap‖ ≤ M)
    (hSmall : M * ‖D - L‖ < 1) :
    (D.comp phase.ker.subtypeL).IsInvertible := by
  let : CompleteSpace phase.ker := phase.isClosed_ker.completeSpace_coe
  have hEq : L.comp phase.ker.subtypeL = S.toContinuousLinearMap := by
    ext v
    exact hS v
  have hBase : (L.comp phase.ker.subtypeL).IsInvertible := by
    rw [hEq]
    exact ContinuousLinearMap.isInvertible_equiv
  have hInv : ‖(L.comp phase.ker.subtypeL).inverse‖ ≤ M := by
    rw [hEq, ContinuousLinearMap.inverse_equiv]
    exact hM
  apply hBase.of_mul_norm_sub_lt hInv
  exact (mul_le_mul_of_nonneg_left (norm_restriction_sub_le D L phase.ker)
    ((norm_nonneg S.symm.toContinuousLinearMap).trans hM)).trans_lt hSmall

/-- The same original phase supplies full index one for the perturbed
derivative.  Only the operator estimate and the original inverse enter. -/
theorem fredholm_index_one_of_norm_sub [CompleteSpace X] [CompleteSpace Y]
    (D L : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (hPhase : Surjective phase)
    (S : phase.ker ≃L[ℝ] Y) (hS : ∀ v : phase.ker, L v.val = S v)
    {M : ℝ} (hM : ‖S.symm.toContinuousLinearMap‖ ≤ M)
    (hSmall : M * ‖D - L‖ < 1) :
    D.IsFredholm ∧ D.index = 1 :=
  fredholm_index_one_of_slice D phase hPhase
    (slice_isInvertible_of_norm_sub D L phase S hS hM hSmall).bijective

/-- The quadratic remainder estimate on the original common ball gives
the required perturbation size at the small corrected point.  No Fredholm
or index assumption is made at that point. -/
theorem fredholm_index_one_of_quadratic_remainder
    [CompleteSpace X] [CompleteSpace Y]
    (f : X → Y) (L A : X →L[ℝ] Y)
    (phase : X →L[ℝ] ℝ) (hPhase : Surjective phase)
    (S : phase.ker ≃L[ℝ] Y) (hS : ∀ v : phase.ker, L v.val = S v)
    {M C ρ : ℝ} (hM : ‖S.symm.toContinuousLinearMap‖ ≤ M) (hC : 0 ≤ C)
    (hQuadratic : ∀ u ∈ Metric.closedBall (0 : X) ρ,
      ∀ v ∈ Metric.closedBall (0 : X) ρ,
      ‖(f u - f 0 - L u) - (f v - f 0 - L v)‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    {x : X} (hx : ‖x‖ < ρ) (hf : HasFDerivAt f A x)
    (hSmall : M * (2 * C * ‖x‖) < 1) :
    A.IsFredholm ∧ A.index = 1 := by
  apply fredholm_index_one_of_norm_sub A L phase hPhase S hS hM
  exact (mul_le_mul_of_nonneg_left
    (norm_derivative_sub_le_of_quadratic_remainder f L A hC hQuadratic hx hf)
    ((norm_nonneg S.symm.toContinuousLinearMap).trans hM)).trans_lt hSmall

end JainFirst.Unconditional.ContinuationBreakingIndex
