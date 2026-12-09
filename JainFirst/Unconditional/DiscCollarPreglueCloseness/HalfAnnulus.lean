module

public import JainFirst.StripBubble3Boundary
import all JainFirst.StripBubble3Boundary
import all TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Elementary half-annulus calculus for the original disc neck

These three generic proofs are retained verbatim from
`JainFirst.Pairwise.TrineHeightCriticalClassShell`, with a private contribution
namespace and only their actual elementary imports. This avoids importing
unrelated critical-class selection constructions when checking the original
disc preglue comparison. The statements, original source derivative, boundary
rays and target norms are unchanged; the existing peer module is preserved.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness.HalfAnnulus

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

section Normed

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Arc-and-ray control on a closed half-annulus for an arbitrary real
normed target. Both real boundary rays are included. -/
theorem halfAnnulus_norm_sub_le_of_uniform_derivative
    {f : ℂ → W} {a b K : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hdiff : ∀ z, 0 ≤ z.im → a ≤ ‖z‖ → ‖z‖ ≤ b →
      DifferentiableWithinAt ℝ f boundaryHalfPlane z)
    (hder : ∀ z, 0 ≤ z.im → a ≤ ‖z‖ → ‖z‖ ≤ b →
      ‖fderivWithin ℝ f boundaryHalfPlane z‖ ≤ K)
    {x y : ℂ} (hx : 0 ≤ x.im ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ b)
    (hy : 0 ≤ y.im ∧ a ≤ ‖y‖ ∧ ‖y‖ ≤ b) :
    ‖f x - f y‖ ≤ (Real.pi + 1) * b * K := by
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [norm_sub_rev]
    exact this hy hx (le_of_not_ge hxy)
  have hx0 : 0 < ‖x‖ := ha.trans_le hx.2.1
  have harg (z : ℂ) (hz : 0 ≤ z.im) : arg z ∈ Icc 0 Real.pi :=
    ⟨arg_nonneg_iff.2 hz, arg_le_pi _⟩
  have him {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 Real.pi) :
      0 ≤ (circleMap 0 r θ).im := by
    simpa [circleMap] using mul_nonneg hr
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have harc := TauCeti.norm_sub_circleMap_le_pi_mul
    (s := boundaryHalfPlane) (T := Icc 0 Real.pi) (z₀ := 0) (u := f)
    (ρ := ‖x‖) (M := K) (convex_Icc 0 Real.pi) hx0.le
    (fun θ hθ ↦ him hx0.le hθ)
    (fun θ hθ ↦ hdiff _ (him hx0.le hθ)
      (by rw [norm_circleMap_zero, abs_of_nonneg hx0.le]; exact hx.2.1)
      (by rw [norm_circleMap_zero, abs_of_nonneg hx0.le]; exact hx.2.2))
    (fun θ hθ ↦ hder _ (him hx0.le hθ)
      (by rw [norm_circleMap_zero, abs_of_nonneg hx0.le]; exact hx.2.1)
      (by rw [norm_circleMap_zero, abs_of_nonneg hx0.le]; exact hx.2.2))
    (harg x hx.1) (harg y hy.1) (by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(harg x hx.1).1, (harg x hx.1).2,
        (harg y hy.1).1, (harg y hy.1).2])
  have hrad := (convex_Icc ‖x‖ ‖y‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ ↦ f (circleMap 0 r (arg y)))
    (f' := fun r ↦ fderivWithin ℝ f boundaryHalfPlane (circleMap 0 r (arg y))
      (exp (arg y * I)))
    (C := K) (fun r hr ↦ by
      have hr0 : 0 < r := hx0.trans_le hr.1
      have hd := hdiff (circleMap 0 r (arg y)) (him hr0.le (harg y hy.1))
        (by rw [norm_circleMap_zero, abs_of_nonneg hr0.le]; exact hx.2.1.trans hr.1)
        (by rw [norm_circleMap_zero, abs_of_nonneg hr0.le]; exact hr.2.trans hy.2.2)
      exact hd.hasFDerivWithinAt.comp_hasDerivWithinAt r
        (hasDerivAt_circleMap_radius 0 r (arg y)).hasDerivWithinAt
        (fun s hs ↦ him (hx0.le.trans hs.1) (harg y hy.1)))
    (fun r hr ↦ by
      have hr0 : 0 ≤ r := hx0.le.trans hr.1
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_exp_ofReal_mul_I, mul_one]
      exact hder _ (him hr0 (harg y hy.1))
        (by rw [norm_circleMap_zero, abs_of_nonneg hr0]; exact hx.2.1.trans hr.1)
        (by rw [norm_circleMap_zero, abs_of_nonneg hr0]; exact hr.2.trans hy.2.2))
    (show ‖x‖ ∈ Icc ‖x‖ ‖y‖ from ⟨le_rfl, hxy⟩)
    (show ‖y‖ ∈ Icc ‖x‖ ‖y‖ from ⟨hxy, le_rfl⟩)
  have hcx : circleMap 0 ‖x‖ (arg x) = x := by
    simp
  have hcy : circleMap 0 ‖y‖ (arg y) = y := by
    simp
  rw [hcx] at harc
  rw [hcy, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] at hrad
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (f x) (f (circleMap 0 ‖x‖ (arg y))) (f y)
  rw [norm_sub_rev (f (circleMap 0 ‖x‖ (arg y))) (f x)] at harc
  rw [norm_sub_rev (f y) (f (circleMap 0 ‖x‖ (arg y)))] at hrad
  nlinarith [mul_nonneg Real.pi_pos.le hK,
    mul_le_mul_of_nonneg_right hx.2.2 (mul_nonneg Real.pi_pos.le hK),
    mul_le_mul_of_nonneg_right hy.2.2 hK, mul_nonneg hx0.le hK]

/-- A ratio-two shell has small image whenever the distance-weighted
full derivative is small. -/
theorem halfAnnulus_norm_sub_le_of_scaled_derivative
    {f : ℂ → W} {a b κ : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ) (hab : b ≤ 2 * a)
    (hdiff : ∀ z, 0 ≤ z.im → a ≤ ‖z‖ → ‖z‖ ≤ b →
      DifferentiableWithinAt ℝ f boundaryHalfPlane z)
    (hder : ∀ z, 0 ≤ z.im → a ≤ ‖z‖ → ‖z‖ ≤ b →
      ‖z‖ * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ≤ κ)
    {x y : ℂ} (hx : 0 ≤ x.im ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ b)
    (hy : 0 ≤ y.im ∧ a ≤ ‖y‖ ∧ ‖y‖ ≤ b) :
    ‖f x - f y‖ ≤ 2 * (Real.pi + 1) * κ := by
  have h := halfAnnulus_norm_sub_le_of_uniform_derivative ha (div_nonneg hκ ha.le)
    hdiff (fun z hz hza hzb ↦ (le_div_iff₀ ha).2 <| by
      have hh := hder z hz hza hzb
      nlinarith [mul_le_mul_of_nonneg_right hza (norm_nonneg
        (fderivWithin ℝ f boundaryHalfPlane z))]) hx hy
  refine h.trans ?_
  have hle := mul_le_mul_of_nonneg_right hab
    (mul_nonneg (show 0 ≤ Real.pi + 1 by positivity) (div_nonneg hκ ha.le))
  have heq : (Real.pi + 1) * (2 * a) * (κ / a) = 2 * (Real.pi + 1) * κ := by
    field_simp
  nlinarith

end Normed

section PhysicalReadout

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Unit boundary coordinates preserve the full physical derivative norm
and differentiability on the closed half-plane near the actual strip edge. -/
theorem boundaryAffine_unit_readout_derivative
    (u : Floer.Strip D input output) {e : M → W}
    (he : ContMDiff I 𝓘(ℝ, W) 1 e) (upper : Bool) (s : ℝ)
    {z : ℂ} (hz : 0 ≤ z.im) (hz1 : ‖z‖ < 1) :
    DifferentiableWithinAt ℝ (e ∘ u.complexMap ∘ boundaryAffine upper s 1)
      boundaryHalfPlane z ∧
    ‖fderivWithin ℝ (e ∘ u.complexMap ∘ boundaryAffine upper s 1) boundaryHalfPlane z‖ =
      ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip (boundaryAffine upper s 1 z)‖ := by
  let S := boundaryHalfPlane ∩ ball (0 : ℂ) 1
  have hzS : z ∈ S := ⟨hz, mem_ball_zero_iff.2 hz1⟩
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hm : MapsTo (boundaryAffine upper s 1) S complexStrip := fun y hy ↦
    boundaryAffine_mem_strip upper s zero_le_one (by norm_num)
      ⟨hy.1, ball_subset_closedBall hy.2⟩
  have hg : ContDiff ℝ 1 (boundaryAffine upper s 1) := by
    cases upper
    · change ContDiff ℝ 1 (fun z : ℂ ↦ (s : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ 1 (fun z : ℂ ↦ (s : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  have hdiff : DifferentiableWithinAt ℝ
      (e ∘ u.complexMap ∘ boundaryAffine upper s 1) S z :=
    ((contMDiffOn_iff_contDiffOn.1
      (he.comp_contMDiffOn (u.complexMap_smooth.of_le (by simp)))).comp
      hg.contDiffOn hm).differentiableOn_one z hzS
  refine ⟨(differentiableWithinAt_inter (isOpen_ball.mem_nhds hzS.2)).1 hdiff, ?_⟩
  have h := u.norm_boundaryAffine_derivative he upper s 1 hzS (hS z hzS) hm
  rw [fderivWithin_inter (isOpen_ball.mem_nhds hzS.2)] at h
  simpa only [abs_one, one_mul] using h

end PhysicalReadout

end JainFirst.Unconditional.DiscCollarPreglueCloseness.HalfAnnulus
