module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.StripGluingInverse
public import JainFirst.StripGluingNewton
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import all JainFirst.NativeInterface.V2.Strips

/-!
# Local quadratic bounds in the native component charts

Smoothness of a realized native section gives a quadratic remainder estimate
on a positive ball about any component. Surjective Fredholmness gives uniformly
bounded right inverses on a possibly smaller ball. Both conclusions use the
actual derivative and the original source and target norms.

The radii and constants here depend on the component chart. This does not assert
uniformity along a family of preglued maps: constructing compatible charts and
controlling their derivatives uniformly as the neck grows remains necessary.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Local

variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness alone gives a quadratic estimate in the unchanged source and
target norms on a positive ball about the specified point. -/
theorem exists_localQuadraticEstimate {f : B → F} {U : Set B} {b : B}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hb : b ∈ U) :
    ∃ r > 0, closedBall b r ⊆ U ∧
      NativeInterface.QuadraticEstimateAcceptance
        (fun _ : Unit ↦ fun x ↦ f (b + x)) (fun _ ↦ fderiv ℝ f b) univ r := by
  obtain ⟨K, S, hS, hLip⟩ :=
    ((hf.contDiffAt (hU.mem_nhds hb)).fderiv_right (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hb) hS)
  have hclosed : closedBall b (ε / 2) ⊆ U ∩ S := by
    intro x hx
    exact hball (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hε)))
  have hbS : b ∈ S := (hclosed (mem_closedBall_self (by positivity))).2
  have hshift (x : B) (hx : x ∈ closedBall 0 (ε / 2)) : b + x ∈ U ∩ S := by
    apply hclosed
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hx
  let g := fun x ↦ f (b + x)
  have hd (x : B) (hx : x ∈ closedBall 0 (ε / 2)) :
      HasFDerivAt g (fderiv ℝ f (b + x)) x := by
    have hfx := (hf.differentiableOn (by simp) (b + x) (hshift x hx).1).differentiableAt
      (hU.mem_nhds (hshift x hx).1)
    simpa only [g, Function.comp_def, ContinuousLinearMap.comp_id] using
      hfx.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add b)
  have hderiv (x : B) (hx : x ∈ closedBall 0 (ε / 2)) :
      ‖fderiv ℝ g x - fderiv ℝ f b‖ ≤ K * ‖x‖ := by
    rw [(hd x hx).fderiv]
    simpa only [dist_eq_norm, add_sub_cancel_left] using
      hLip.dist_le_mul (b + x) (hshift x hx).2 b hbS
  refine ⟨ε / 2, half_pos hε, fun x hx ↦ (hclosed hx).1, K, K.coe_nonneg, ?_⟩
  intro _ _ x hx y hy
  have hq := StripGluing.quadratic_estimate_of_derivative_bound K.coe_nonneg
    (fun x hx ↦ (hd x hx).differentiableAt) hderiv hx hy
  have heq : StripGluing.remainder g (fderiv ℝ f b) x -
      StripGluing.remainder g (fderiv ℝ f b) y =
        f (b + x) - f (b + y) - fderiv ℝ f b (x - y) := by
    simp only [StripGluing.remainder, g, map_sub]
    abel
  rwa [heq] at hq

/-- A smooth section with a surjective Fredholm derivative has a uniform
right-inverse bound in an actual neighbourhood of the component. -/
theorem exists_localUniformRightInverse [CompleteSpace F]
    {f : B → F} {U : Set B} {b : B}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hb : b ∈ U)
    (hFred : (fderiv ℝ f b).IsFredholm) (honto : Surjective (fderiv ℝ f b)) :
    ∃ r > 0, ball b r ⊆ U ∧
      NativeInterface.UniformRightInverseAcceptance (fderiv ℝ f) (ball b r) := by
  obtain ⟨Q, hQ⟩ := StripGluing.exists_rightInverse_of_surjective_fredholm _ hFred honto
  have hD : ContinuousAt (fderiv ℝ f) b :=
    ((hf.contDiffAt (hU.mem_nhds hb)).fderiv_right (m := 0) (by simp)).continuousAt
  have herror : ContinuousAt
      (fun x ↦ ‖(fderiv ℝ f x).comp Q - ContinuousLinearMap.id ℝ F‖) b :=
    ((hD.clm_comp continuousAt_const).sub continuousAt_const).norm
  have hsmall : ∀ᶠ x in 𝓝 b,
      ‖(fderiv ℝ f x).comp Q - ContinuousLinearMap.id ℝ F‖ < 1 / 2 := by
    have h := herror.eventually (gt_mem_nhds (show
        ‖(fderiv ℝ f b).comp Q - ContinuousLinearMap.id ℝ F‖ < 1 / 2 by
      rw [hQ, sub_self, norm_zero]
      norm_num))
    exact h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hb) hsmall)
  refine ⟨r, hr, fun x hx ↦ (hball hx).1, 2 * ‖Q‖, by positivity, ?_⟩
  intro x hx
  exact StripGluing.exists_rightInverse_of_approx_half _ Q (hball hx).2.le

end Local

section Native

open NativeInterface NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
  {lower upper : BraneData I M}

/-- The component quadratic estimate follows from the native section realization,
with no additional differentiability or coefficient hypotheses. -/
theorem stripChart_localQuadraticEstimate (c : StripChart A input output p δ)
    (hc : c.SectionRealized A input output lower upper)
    (b : StripW1p δ c.planes p) (hb : b ∈ c.region) :
    ∃ r > 0, closedBall b r ⊆ c.region ∧
      QuadraticEstimateAcceptance (fun _ : Unit ↦ fun x ↦ c.sectionMap (b + x))
        (fun _ ↦ fderiv ℝ c.sectionMap b) univ r := by
  obtain ⟨_, _, _, _, hU, _, _, hf, _⟩ := hc
  exact exists_localQuadraticEstimate hU hf hb

end Native

end JainFirst.Native.BlockG3
