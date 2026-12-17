module

public import JainFirst.DiscSobolev
public import JainFirst.StripBubble4Regularity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import all JainFirst.DiscSobolev

/-! Closed-disc first jets give strong convergence in the actual weak
graph norm, with the same continuous trace and the same interior map. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2400000

local notation "K" => closedBall (0 : ℂ) 1

private theorem uniqueDiff_closedDisc : UniqueDiffOn ℝ K := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A map smooth on the closed disc gives a field in the exact weak
graph norm with the same values and genuine within derivatives. -/
theorem exists_of_contDiffOn_closedDisc {f : ℂ → E} (hf : ContDiffOn ℝ 1 f K) :
    ∃ u : DiscW1p E p, valueL u =ᵐ[discMeasure] f ∧
      derivativeL u =ᵐ[discMeasure] fderivWithin ℝ f K := by
  have hK := isCompact_closedBall (0 : ℂ) 1
  have hdisc := disc.isOpen.measurableSet
  have hC := hf.continuousOn_fderivWithin uniqueDiff_closedDisc le_rfl
  refine exists_of_hasWeakFDerivOn
    (hf.continuousOn.memLp_restrict_of_subset_isCompact hK hdisc ball_subset_closedBall _)
    (hC.memLp_restrict_of_subset_isCompact hK hdisc ball_subset_closedBall _) ?_
  apply (hf.mono ball_subset_closedBall).hasWeakFDerivOn_fderiv.congr_ae_deriv
  filter_upwards [ae_restrict_mem hdisc] with z hz
  exact (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)).symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem tendsto_discLp_of_uniformClosed (hp : p ≠ ⊤)
    {f : ℕ → ℂ → E} {f₀ : ℂ → E} {u : ℕ → DiscLp E p} {u₀ : DiscLp E p}
    (hu : ∀ᶠ n in atTop, u n =ᵐ[discMeasure] f n) (hu₀ : u₀ =ᵐ[discMeasure] f₀)
    (h : TendstoUniformlyOn f f₀ atTop K) : Tendsto u atTop (𝓝 u₀) := by
  let : IsFiniteMeasure discMeasure :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top (μ := (volume : Measure ℂ))⟩
  have hM : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) discMeasure :=
    hu.mono fun n hn ↦ (Lp.aestronglyMeasurable (u n)).congr hn
  have hbd : ∀ᶠ n in atTop, ∀ᵐ z ∂discMeasure, ‖f n z - f₀ z‖ₑ ≤ (1 : ℝ≥0) * ‖(1 : ℝ)‖ₑ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem disc.isOpen.measurableSet] with z hz
    have hnorm : ‖f n z - f₀ z‖ ≤ 1 := by
      simpa only [dist_comm, dist_eq_norm] using (hn z (ball_subset_closedBall hz)).le
    simpa only [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le, norm_one] using hnorm
  have hl : ∀ᵐ z ∂discMeasure, Tendsto (fun n ↦ f n z) atTop (𝓝 (f₀ z)) := by
    filter_upwards [ae_restrict_mem disc.isOpen.measurableSet] with z hz
    exact h.tendsto_at (ball_subset_closedBall hz)
  have he := tendsto_eLpNorm_sub_of_ae_tendsto hp hM (memLp_const (p := p) (1 : ℝ)) hbd hl
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u u₀).2
  apply he.congr'
  filter_upwards [hu] with n hn
  exact eLpNorm_congr_ae (hn.sub hu₀).symm

/-- Uniform convergence of the actual compact-disc values and first
within derivatives implies strong convergence in the weak graph norm. -/
theorem tendsto_discW1p_of_uniformClosed (hp : p ≠ ⊤)
    {f : ℕ → ℂ → E} {f₀ : ℂ → E} {u : ℕ → DiscW1p E p} {u₀ : DiscW1p E p}
    (hu : ∀ᶠ n in atTop, valueL (u n) =ᵐ[discMeasure] f n ∧
      derivativeL (u n) =ᵐ[discMeasure] fderivWithin ℝ (f n) K)
    (hu₀ : valueL u₀ =ᵐ[discMeasure] f₀ ∧ derivativeL u₀ =ᵐ[discMeasure] fderivWithin ℝ f₀ K)
    (hval : TendstoUniformlyOn f f₀ atTop K)
    (hder : TendstoUniformlyOn (fun n ↦ fderivWithin ℝ (f n) K) (fderivWithin ℝ f₀ K) atTop K) :
    Tendsto u atTop (𝓝 u₀) := by
  have hv := tendsto_discLp_of_uniformClosed hp (hu.mono fun _ h ↦ h.1) hu₀.1 hval
  have hd := tendsto_discLp_of_uniformClosed hp (hu.mono fun _ h ↦ h.2) hu₀.2 hder
  apply tendsto_iff_dist_tendsto_zero.2
  have hN : Tendsto (fun n ↦ dist (valueL (u n)) (valueL u₀) + dist (derivativeL (u n)) (derivativeL u₀))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.1 hv).add (tendsto_iff_dist_tendsto_zero.1 hd)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hN
  have hB : ‖u n - u₀‖ ≤ ‖valueL (u n - u₀)‖ + ‖derivativeL (u n - u₀)‖ := by
    simpa only [valueL, derivativeL, WeakDerivStep.prevL_apply, WeakDerivStep.weakFDerivL_apply]
      using WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv
        (ContinuousLinearMap.id ℝ (DiscLp E p)) (u n - u₀)
  simpa only [dist_eq_norm, map_sub] using hB

/-- The zeroth and first affine jet convergence is exactly the
value-and-derivative convergence required by the graph norm. -/
theorem tendsto_discW1p_of_uniformClosedJets (hp : p ≠ ⊤)
    {f : ℕ → ℂ → E} {f₀ : ℂ → E} {u : ℕ → DiscW1p E p} {u₀ : DiscW1p E p}
    (hu : ∀ᶠ n in atTop, valueL (u n) =ᵐ[discMeasure] f n ∧
      derivativeL (u n) =ᵐ[discMeasure] fderivWithin ℝ (f n) K)
    (hu₀ : valueL u₀ =ᵐ[discMeasure] f₀ ∧ derivativeL u₀ =ᵐ[discMeasure] fderivWithin ℝ f₀ K)
    (hj : ∀ j : ℕ, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ j (f n) K)
      (iteratedFDerivWithin ℝ j f₀ K) atTop K) :
    Tendsto u atTop (𝓝 u₀) := by
  apply tendsto_discW1p_of_uniformClosed hp hu hu₀
  · simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hj 0
  · exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
      (JainFirst.HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
        uniqueDiff_closedDisc (hj 1).tendstoLocallyUniformlyOn)

end JainFirst.DiscSobolev
