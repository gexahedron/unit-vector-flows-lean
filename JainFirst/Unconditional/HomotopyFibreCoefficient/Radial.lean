module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform

/-!
# Radial coefficient with an arbitrary centre residual

Integrate the full vertical differential, including the column for the
parameter increment. The affine constant is retained through the exact
fundamental theorem of calculus identity.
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

/-- The averaged differential, with the background unchanged. -/
def radial (b : F × X → Y) (k : F) (x : X) : X →L[ℝ] Y :=
  ∫ t : ℝ in 0..1, vertical b (k,t • x)

variable {b : F × X → Y}
  (hb : ∀ a ∈ K ×ˢ closedBall (0 : X) r, ContDiffAt ℝ ∞ b a)

include hb in
theorem radial_continuous {k : F} (hk : k ∈ K) {x : X} (hx : x ∈ closedBall (0 : X) r) :
    ContinuousOn (fun t : ℝ ↦ vertical b (k,t • x)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hc : Continuous (fun t : ℝ ↦ (k,t • x)) :=
    continuous_const.prodMk (continuous_id.smul continuous_const)
  exact ((vertical_smooth (hb (k,t • x) ⟨hk,radial_mem hx ht⟩)).continuousAt.comp
    (f := fun t : ℝ ↦ (k,t • x)) hc.continuousAt).continuousWithinAt

include hb in
/-- The formula does not suppose that the centre solves the equation. -/
theorem radial_apply [CompleteSpace Y] {k : F} (hk : k ∈ K)
    {x : X} (hx : x ∈ closedBall (0 : X) r) :
    radial b k x x = b (k,x) - b (k,0) := by
  have hc := radial_continuous hb hk hx
  unfold radial
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable (μ := volume)) x]
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z : ℝ ↦ b (k,z • x)) (vertical b (k,t • x) x) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hg : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hj : HasDerivAt (fun s : ℝ ↦ (k,s • x)) (0,x) t :=
      (hasDerivAt_const t k).prodMk hg
    exact ((hb (k,t • x) ⟨hk,radial_mem hx ht⟩).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hj
  simpa only [one_smul, zero_smul] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    hd (hc.clm_apply continuousOn_const).intervalIntegrable

include hb in
/-- Lipschitz bound for the full radial column, uniform over the compact
background and independent of the first jet on which the column acts. -/
theorem uniform_radial [ProperSpace X] (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ K, ∀ x ∈ closedBall (0 : X) r, ∀ y ∈ closedBall (0 : X) r,
      ‖radial b k x - radial b k y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C,hC,h⟩ := uniform_fibre hK (f := vertical b) (fun a ha ↦ vertical_smooth (hb a ha))
  refine ⟨C,hC,?_⟩
  intro k hk x hx y hy
  have hxy (t : ℝ) (ht : t ∈ Ι (0 : ℝ) 1) :
      ‖vertical b (k,t • x) - vertical b (k,t • y)‖ ≤ C * ‖x-y‖ := by
    rw [uIoc_of_le zero_le_one] at ht
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
    refine (h k hk _ (radial_mem hx hm) _ (radial_mem hy hm)).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hm.2
  unfold radial
  rw [← intervalIntegral.integral_sub (radial_continuous hb hk hx).intervalIntegrable
    (radial_continuous hb hk hy).intervalIntegrable]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hxy

end JainFirst.Unconditional.HomotopyFibreCoefficient
