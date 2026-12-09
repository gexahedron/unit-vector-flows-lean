module

public import Mathlib.Analysis.Normed.Operator.Basic

/-! An exact dual test for the norm of a right inverse. The operator
may have a nontrivial kernel. In particular the test does not confuse a
nearly null primal vector with an approximate cokernel element. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem norm_rightInverse_dual_probe
    (D : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (ℓ : Y →L[ℝ] Z) : ‖ℓ‖ ≤ ‖ℓ.comp D‖ * ‖Q‖ := by
  have hcomp : ℓ = (ℓ.comp D).comp Q := by
    apply ContinuousLinearMap.ext
    intro y
    have hy : D (Q y) = y := DFunLike.congr_fun hQ y
    change ℓ y = ℓ (D (Q y))
    rw [hy]
  conv_lhs => rw [hcomp]
  exact (ℓ.comp D).opNorm_comp_le Q

/-- Residual and normalization estimates may be established in the
original norm on a dense smooth core and then supplied to this bound. -/
theorem bound_on_rightInverse_forces_dual_residual
    (D : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (ℓ : Y →L[ℝ] Z) {c e M : ℝ} (he : 0 ≤ e)
    (hc : c ≤ ‖ℓ‖) (hsmall : ‖ℓ.comp D‖ ≤ e) (hM : ‖Q‖ ≤ M) :
    c ≤ e * M :=
  hc.trans ((norm_rightInverse_dual_probe D Q hQ ℓ).trans
    (mul_le_mul hsmall hM (norm_nonneg _) he))

theorem no_bounded_rightInverse_of_dual_probe
    (D : X →L[ℝ] Y) (ℓ : Y →L[ℝ] Z)
    {c e M : ℝ} (he : 0 ≤ e) (hc : c ≤ ‖ℓ‖) (hsmall : ‖ℓ.comp D‖ ≤ e)
    (hbad : e * M < c) :
    ¬ ∃ Q : Y →L[ℝ] X, D.comp Q = ContinuousLinearMap.id ℝ Y ∧ ‖Q‖ ≤ M := by
  rintro ⟨Q,hQ,hM⟩
  exact (not_lt_of_ge (bound_on_rightInverse_forces_dual_residual
    D Q hQ ℓ he hc hsmall hM)) hbad

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_rightInverse_dual_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_rightInverse_dual_probe

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.no_bounded_rightInverse_of_dual_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.no_bounded_rightInverse_of_dual_probe
