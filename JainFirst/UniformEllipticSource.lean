module

public import JainFirst.HigherConvergenceBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Source changes for derivative equicontinuity

A fixed smooth inverse source change transports derivative equicontinuity, including
within derivatives on a closed source. The derivative domains and the filters on which
equicontinuity holds may differ, as they do for a punctured closed disc.
-/

public noncomputable section

open ContinuousLinearMap Filter Function Metric Set Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

/-- Composition of two equicontinuous families of linear maps is equicontinuous if both
families are bounded at the base point. -/
theorem equicontinuousWithinAt_clm_comp {ι X E V W : Type*}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ι → X → V →L[ℝ] W} {R : ι → X → E →L[ℝ] V} {S : Set X} {x : X}
    (hL : EquicontinuousWithinAt L S x) (hR : EquicontinuousWithinAt R S x)
    {B : ℝ} (hB : ∀ n, ‖L n x‖ ≤ B ∧ ‖R n x‖ ≤ B) :
    EquicontinuousWithinAt (fun n z ↦ (L n z).comp (R n z)) S x := by
  let C := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hL hR ⊢
  intro ε hε
  let r := min 1 (ε / (3 * C))
  have hr : 0 < r := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [hL r hr, hR r hr] with z hLz hRz n
  have h₁ : ‖L n x - L n z‖ < r := by simpa only [dist_eq_norm] using hLz n
  have h₂ : ‖R n x - R n z‖ < r := by simpa only [dist_eq_norm] using hRz n
  have hRz' : ‖R n z‖ ≤ C := by
    have h := norm_le_norm_add_norm_sub (R n x) (R n z)
    dsimp [C]
    linarith [h₂.le.trans (min_le_left _ _), (hB n).2, le_abs_self B]
  have hLx : ‖L n x‖ ≤ C := (hB n).1.trans (by dsimp [C]; linarith [le_abs_self B])
  rw [dist_eq_norm, show (L n x).comp (R n x) - (L n z).comp (R n z) =
      (L n x).comp (R n x - R n z) + (L n x - L n z).comp (R n z) by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
        abel]
  have ha := (opNorm_comp_le (L n x) (R n x - R n z)).trans
    (mul_le_mul_of_nonneg_right hLx (norm_nonneg _))
  have hb := (opNorm_comp_le (L n x - L n z) (R n z)).trans
    (mul_le_mul_of_nonneg_left hRz' (norm_nonneg _))
  have hr' : r * (3 * C) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine (norm_add_le _ _).trans_lt ?_
  nlinarith [mul_lt_mul_of_pos_left h₂ hC, mul_lt_mul_of_pos_right h₁ hC,
    mul_nonneg hC.le hr.le]

/-- Derivative equicontinuity descends through a fixed inverse source chart. The curves
need only be differentiable within their respective derivative domains. -/
theorem equicontinuousWithinAt_fderivWithin_of_source_inverse
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℕ → ℂ → W} {D S T : Set ℂ} {x y : ℂ} {g c : ℂ → ℂ}
    (hx : x ∈ D) (hD : UniqueDiffOn ℝ D)
    (hv : ∀ n, DifferentiableOn ℝ (f n ∘ g) S)
    (hc : ContDiffAt ℝ 2 c x) (hcx : c x = y) (hm : MapsTo c D S)
    (hgc : ∀ᶠ z in 𝓝[D] x, g (c z) = z)
    (ht : Tendsto c (𝓝[D] x) (𝓝[T] y))
    (he : EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (f n ∘ g) S) T y)
    {B : ℝ} (hB : ∀ n, ‖fderivWithin ℝ (f n ∘ g) S y‖ ≤ B) :
    EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (f n) D) D x := by
  have he' : EquicontinuousWithinAt
      (fun n z ↦ fderivWithin ℝ (f n ∘ g) S (c z)) D x := by
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at he ⊢
    intro ε hε
    simpa only [hcx] using ht.eventually (he ε hε)
  have hcD : ContinuousWithinAt (fderiv ℝ c) D x :=
    (hc.continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hcE : EquicontinuousWithinAt (fun _ : ℕ ↦ fderiv ℝ c) D x := by
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro ε hε
    filter_upwards [hcD.tendsto.eventually (ball_mem_nhds _ hε)] with z hz n
    simpa only [mem_ball, dist_comm] using hz
  have hcomp := equicontinuousWithinAt_clm_comp he' hcE
    (B := max B ‖fderiv ℝ c x‖) (fun n ↦ by
      constructor
      · simpa only [hcx] using (hB n).trans (le_max_left _ _)
      · exact le_max_right _ _)
  have hnear : ∀ᶠ z in 𝓝[D] x, ∀ n,
      fderivWithin ℝ (f n) D z =
        (fderivWithin ℝ (f n ∘ g) S (c z)).comp (fderiv ℝ c z) := by
    have hcn := (hc.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mono
      fun z hz ↦ hz.differentiableAt (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcn,
      eventually_eventually_nhdsWithin.2 hgc] with z hz hcz hgcz n
    have heq : (f n ∘ g) ∘ c =ᶠ[𝓝[D] z] f n :=
      hgcz.mono fun w hw ↦ congrArg (f n) hw
    have hchain := ((hv n _ (hm hz)).hasFDerivWithinAt.comp z
      hcz.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hD z hz)
    rw [← heq.fderivWithin_eq_of_mem hz, hchain]
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hcomp ⊢
  intro ε hε
  filter_upwards [hcomp ε hε, hnear] with z hz hzn n
  rw [mem_of_mem_nhdsWithin hx hnear n, hzn n]
  exact hz n

end JainFirst.HigherConvergence
