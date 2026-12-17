module
public import JainFirst.Analysis.CompactRangeSuperposition
import all JainFirst.Analysis.CompactRangeSuperposition

/-! Native coefficient rates near a compact actual chord end.
The original end profile and exponential rate are unchanged, even
when the feature bundle is not finite-dimensional. -/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The same quantitative input rate transfers to the true smooth
coefficient map, uniformly on the whole original closed chord width.
Only the genuine compact end needs a positive thickening in the
native coefficient domain. -/
theorem map_closedWidth_tail_rate_of_actualCompactEnd
    (f : X → Y) {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (u : ℝ × ℝ → X) (v : ℝ → X) (hv : MapsTo v (Icc 0 1) K)
    {l : Filter ℝ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ l (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s,t) - v t‖ ≤ B * ρ s) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f (u (s,t)) - f (v t)‖ ≤ A * ρ s := by
  obtain ⟨r,hr,C,hC,hN,hD,_⟩ := exists_fderiv_bound_near_compact hK hU hKU hf
  have hρB : Tendsto (fun s ↦ B * ρ s) l (𝓝 0) := by
    simpa only [mul_zero] using hρ.const_mul B
  refine ⟨C*B,mul_nonneg hC.le hB,?_⟩
  filter_upwards [hRate,hρB.eventually (Iio_mem_nhds hr)] with s hs hrho t ht
  have hvK : v t ∈ K := hv ht
  have hUV : u (s,t) ∈ ball (v t) r := by
    rw [mem_ball, dist_eq_norm]
    exact (hs t ht).trans_lt hrho
  have hBsub : ball (v t) r ⊆ thickening r K := by
    intro y hy
    exact mem_thickening_iff.2 ⟨v t,hvK,mem_ball.1 hy⟩
  have hFd (y : X) (hy : y ∈ ball (v t) r) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hU.mem_nhds (hN (hBsub hy)))).differentiableAt (by simp)
  calc
    ‖f (u (s,t)) - f (v t)‖ ≤ C * ‖u (s,t) - v t‖ :=
      (convex_ball (v t) r).norm_image_sub_le_of_norm_fderiv_le hFd
        (fun y hy ↦ hD y (hBsub hy)) (mem_ball_self hr) hUV
    _ ≤ C * (B * ρ s) := mul_le_mul_of_nonneg_left (hs t ht) hC.le
    _ = (C*B) * ρ s := (mul_assoc _ _ _).symm

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.map_closedWidth_tail_rate_of_actualCompactEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_closedWidth_tail_rate_of_actualCompactEnd

end JainFirst.Unconditional.ContinuationActualIndex
