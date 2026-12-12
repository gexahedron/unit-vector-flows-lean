module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith

/-!
# Uniform estimates along a fibre

The background ranges over a compact set of bounded jets. Only the
fibre has to be convex. In particular there is no convexity assumption
on the admissible frames.
-/

@[expose] public noncomputable section

open Function Metric MeasureTheory Set
open scoped ContDiff Interval Topology

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {F X Y : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set F} {r : ℝ}

/-- The vertical differential acts on both the state value and the
increment if the fibre contains that real coordinate. -/
def vertical (b : F × X → Y) (a : F × X) : X →L[ℝ] Y :=
  (fderiv ℝ b a).comp (ContinuousLinearMap.inr ℝ F X)

theorem vertical_smooth {b : F × X → Y} {a : F × X} (h : ContDiffAt ℝ ∞ b a) :
    ContDiffAt ℝ ∞ (vertical b) a :=
  (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

/-- A common Lipschitz constant on all the closed fibres. -/
theorem uniform_fibre [ProperSpace X] (hK : IsCompact K)
    {f : F × X → Y} (hf : ∀ a ∈ K ×ˢ closedBall (0 : X) r, ContDiffAt ℝ ∞ f a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ K, ∀ x ∈ closedBall (0 : X) r, ∀ y ∈ closedBall (0 : X) r,
      ‖f (k,x) - f (k,y)‖ ≤ C * ‖x - y‖ := by
  have hc : ContinuousOn (fderiv ℝ f) (K ×ˢ closedBall (0 : X) r) :=
    fun a ha ↦ ((hf a ha).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0 : X) r)).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro k hk x hx y hy
  let S := ({k} : Set F) ×ˢ closedBall (0 : X) r
  have hS : S ⊆ K ×ˢ closedBall (0 : X) r :=
    Set.prod_mono (singleton_subset_iff.mpr hk) (Subset.refl _)
  have hd (a : F × X) (ha : a ∈ S) : DifferentiableAt ℝ f a :=
    (hf a (hS ha)).differentiableAt (by simp)
  have hB (a : F × X) (ha : a ∈ S) : ‖fderiv ℝ f a‖ ≤ max C 0 :=
    (hC a (hS ha)).trans (le_max_left _ _)
  have hcv : Convex ℝ S := (convex_singleton k).prod (convex_closedBall _ _)
  have h := hcv.norm_image_sub_le_of_norm_fderiv_le hd hB
    (show (k,y) ∈ S from ⟨rfl,hy⟩) (show (k,x) ∈ S from ⟨rfl,hx⟩)
  simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_right (norm_nonneg _)] using h

/-- A radial segment in the closed ball stays in that same ball. -/
theorem radial_mem {x : X} (hx : x ∈ closedBall (0 : X) r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ closedBall (0 : X) r := by
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans (mem_closedBall_zero_iff.mp hx)

end JainFirst.Unconditional.HomotopyFibreCoefficient
