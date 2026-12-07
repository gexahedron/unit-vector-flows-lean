module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A relative parameter multiplier for the actual continuation homotopies

The multiplier vanishes on the identity face and is positive at every
positive finite neck.  It tends to zero at infinite neck, so a fixed central
parameter cannot create an additional continuation datum there.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace JainFirst.Pairwise.NativeRelativeContinuation

set_option backward.isDefEq.respectTransparency false

/-- Flat at the identity face and exponentially decaying at the broken face. -/
def relativeScale (T : ℝ) : ℝ :=
  Real.smoothTransition T * Real.exp (-T)

theorem contDiff_relativeScale : ContDiff ℝ ∞ relativeScale :=
  Real.smoothTransition.contDiff.mul (Real.contDiff_exp.comp contDiff_id.neg)

theorem relativeScale_nonneg (T : ℝ) : 0 ≤ relativeScale T :=
  mul_nonneg (Real.smoothTransition.nonneg T) (Real.exp_pos (-T)).le

theorem relativeScale_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    relativeScale T = 0 := by
  simp [relativeScale, Real.smoothTransition.zero_of_nonpos hT]

@[simp] theorem relativeScale_zero : relativeScale 0 = 0 :=
  relativeScale_eq_zero_of_nonpos le_rfl

theorem relativeScale_pos {T : ℝ} (hT : 0 < T) : 0 < relativeScale T :=
  mul_pos (Real.smoothTransition.pos_of_pos hT) (Real.exp_pos (-T))

theorem relativeScale_le_exp (T : ℝ) :
    relativeScale T ≤ Real.exp (-T) := by
  change Real.smoothTransition T * Real.exp (-T) ≤ Real.exp (-T)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (Real.smoothTransition.le_one T) (Real.exp_pos (-T)).le

theorem relativeScale_le_one {T : ℝ} (hT : 0 ≤ T) :
    relativeScale T ≤ 1 :=
  (relativeScale_le_exp T).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT))

theorem relativeScale_eq_exp {T : ℝ} (hT : 1 ≤ T) :
    relativeScale T = Real.exp (-T) := by
  simp [relativeScale, Real.smoothTransition.one_of_one_le hT]

/-- At the broken face the original central perturbation disappears. -/
theorem tendsto_relativeScale_zero :
    Tendsto relativeScale atTop (𝓝 0) := by
  have h : relativeScale =ᶠ[atTop] fun T : ℝ ↦ Real.exp (-T) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact relativeScale_eq_exp hT
  exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).congr' h.symm

/-- The same fixed parameter tends to zero in its original normed space. -/
theorem tendsto_relativeScale_smul_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : X) :
    Tendsto (fun T : ℝ ↦ relativeScale T • c) atTop (𝓝 0) := by
  simpa only [zero_smul] using
    (tendsto_relativeScale_zero.smul (tendsto_const_nhds (x := c)))

/-- Every finite positive neck retains every original linear parameter direction. -/
theorem relativeScale_smul_surjective
    {X : Type*} [AddCommGroup X] [Module ℝ X] {T : ℝ} (hT : 0 < T) :
    Function.Surjective (fun c : X ↦ relativeScale T • c) := by
  intro c
  refine ⟨(relativeScale T)⁻¹ • c, ?_⟩
  change relativeScale T • ((relativeScale T)⁻¹ • c) = c
  rw [smul_smul, mul_inv_cancel₀ (relativeScale_pos hT).ne', one_smul]

end JainFirst.Pairwise.NativeRelativeContinuation
