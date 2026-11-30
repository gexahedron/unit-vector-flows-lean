module

public import JainFirst.Native.StripAnalysis.StripLagrangianProjectionTransition
public import JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Norm and derivative bounds for the near-identity Lagrangian projection transition. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Endomorphism" => (V →L[ℝ] V)

/-- The near-identity part of the projector transition is bounded by the projector difference. -/
theorem norm_stripProjectionTransition_sub_one_le (P Q : Submodule ℝ V) :
    ‖stripProjectionTransition P.starProjection Q.starProjection - 1‖ ≤
      3 * ‖Q.starProjection - P.starProjection‖ := by
  have hp := P.starProjection_norm_le
  have h₁ : ‖(1 : Endomorphism)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h : ‖P.starProjection + P.starProjection - 1‖ ≤ 3 :=
    (norm_sub_le _ _).trans (by
      have hs := norm_add_le P.starProjection P.starProjection
      linarith)
  rw [stripProjectionTransition_sub_one _ _ P.isIdempotentElem_starProjection, mul_comm (3 : ℝ)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- Differentiating the same transition controls its derivative by the moving
projector derivative. This uses its actual smooth operator-norm curve. -/
theorem norm_deriv_stripProjectionTransition_sub_one_le
    (P : ℝ → Submodule ℝ V) (Q : Submodule ℝ V)
    (hP : ContDiff ℝ ∞ (fun s ↦ (P s).starProjection)) (s : ℝ) :
    ‖deriv (fun s ↦ stripProjectionTransition (P s).starProjection Q.starProjection - 1) s‖ ≤
      7 * ‖deriv (fun s ↦ (P s).starProjection) s‖ := by
  let p (t : ℝ) := (P t).starProjection
  let q := Q.starProjection
  have h₁ : ‖(1 : Endomorphism)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hp : ‖p s‖ ≤ 1 := (P s).starProjection_norm_le
  have hq : ‖q‖ ≤ 1 := Q.starProjection_norm_le
  have hB : ‖p s + p s - 1‖ ≤ 3 := (norm_sub_le _ _).trans (by
    have h := norm_add_le (p s) (p s)
    linarith)
  have hC : ‖q - p s‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hEq : (fun t ↦ stripProjectionTransition (p t) q - 1) =
      fun t ↦ (q - p t) * (p t + p t - 1) := by
    funext t
    exact stripProjectionTransition_sub_one _ _ (P t).isIdempotentElem_starProjection
  rw [hEq]
  have hp' := (hP.differentiable (by simp) s).hasDerivAt
  have h := ((hasDerivAt_const s q).sub hp').clm_comp
    ((hp'.add hp').sub (hasDerivAt_const s (1 : Endomorphism)))
  have h' : HasDerivAt (fun t ↦ (q - p t) * (p t + p t - 1))
      (-deriv p s * (p s + p s - 1) + (q - p s) * (deriv p s + deriv p s)) s := by
    simpa only [p, Pi.sub_apply, Pi.add_apply, zero_sub, sub_zero, ContinuousLinearMap.mul_def] using h
  rw [h'.deriv]
  calc
    _ ≤ ‖-deriv p s * (p s + p s - 1)‖ + ‖(q - p s) * (deriv p s + deriv p s)‖ :=
      norm_add_le _ _
    _ ≤ ‖deriv p s‖ * 3 + 2 * (‖deriv p s‖ + ‖deriv p s‖) := by
      apply add_le_add
      · exact (norm_mul_le _ _).trans (by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left hB (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul hC (norm_add_le _ _) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

end JainFirst.Native.StripAnalysis

