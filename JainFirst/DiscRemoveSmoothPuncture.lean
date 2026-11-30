module

public import JainFirst.DiscSobolev
public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import all JainFirst.DiscSobolev
import all TauCeti.Analysis.Sobolev.GraphStep.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! Shrinking smooth cutoffs on the actual filled disc graph norm. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 130000

private def unitMarkBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private abbrev markScale (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem markScale_pos (n : ℕ) : 0 < markScale n := by positivity

private theorem markScale_le (n : ℕ) : 1 ≤ markScale n := le_add_of_nonneg_left (Nat.cast_nonneg n)

private def markRescale (a : ℂ) (n : ℕ) (z : ℂ) : ℂ := markScale n • (z - a)

private theorem contDiff_markRescale (a : ℂ) (n : ℕ) : ContDiff ℝ ∞ (markRescale a n) :=
  (contDiff_id.sub contDiff_const).const_smul _

/-- A unit-height cutoff whose support shrinks to the specified mark. -/
def discMarkBump (a : ℂ) (n : ℕ) (z : ℂ) : ℝ := unitMarkBump (markRescale a n z)

theorem contDiff_discMarkBump (a : ℂ) (n : ℕ) : ContDiff ℝ ∞ (discMarkBump a n) :=
  unitMarkBump.contDiff.comp (contDiff_markRescale a n)

theorem discMarkBump_eventually_one (a : ℂ) (n : ℕ) :
    discMarkBump a n =ᶠ[𝓝 a] fun _ ↦ 1 := by
  have hR : markRescale a n a = 0 := by simp [markRescale]
  have hMem : ball (0 : ℂ) unitMarkBump.rIn ∈ 𝓝 (markRescale a n a) := by
    rw [hR]
    exact ball_mem_nhds (0 : ℂ) unitMarkBump.rIn_pos
  have h : ∀ᶠ z in 𝓝 a, markRescale a n z ∈ ball (0 : ℂ) unitMarkBump.rIn :=
    (contDiff_markRescale a n).continuous.continuousAt.tendsto hMem
  exact h.mono fun _ hz ↦ unitMarkBump.one_of_mem_closedBall (ball_subset_closedBall hz)

private theorem discMarkBump_eventually_zero_of_rescale (a : ℂ) (n : ℕ) {z : ℂ}
    (hz : 1 < ‖markRescale a n z‖) : discMarkBump a n =ᶠ[𝓝 z] 0 := by
  have h : ∀ᶠ q in 𝓝 z, 1 < ‖markRescale a n q‖ :=
    (contDiff_markRescale a n).continuous.norm.continuousAt.tendsto
    (Ioi_mem_nhds hz)
  exact h.mono fun q hq ↦ by
    exact unitMarkBump.zero_of_le_dist (by simpa [unitMarkBump, dist_zero_right] using hq.le)

theorem discMarkBump_eventually_locally_zero (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    ∀ᶠ n in (atTop : Filter ℕ), discMarkBump a n =ᶠ[𝓝 z] 0 := by
  have hr : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z - a‖⁻¹)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply discMarkBump_eventually_zero_of_rescale
  rw [markRescale, norm_smul, Real.norm_eq_abs, abs_of_pos (markScale_pos n)]
  refine (inv_mul_cancel₀ hr.ne').symm.trans_lt (mul_lt_mul_of_pos_right ?_ hr)
  have h : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  change ‖z - a‖⁻¹ < (n : ℝ) + 1
  linarith

private theorem exists_markBump_derivative_bound :
    ∃ C ≥ (0 : ℝ), ∀ n (a z : ℂ), ‖fderiv ℝ (discMarkBump a n) z‖ ≤ C * markScale n := by
  have hc := unitMarkBump.contDiff.continuous_fderiv (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hSupport : HasCompactSupport (fderiv ℝ (unitMarkBump : ℂ → ℝ)) :=
    unitMarkBump.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hC := hc.bounded_above_of_compact_support hSupport
  obtain ⟨C, hC⟩ := hC
  refine ⟨max C 0, le_max_right _ _, fun n a z ↦ ?_⟩
  have hL : HasFDerivAt (markRescale a n) (markScale n • .id ℝ ℂ) z := by
    change HasFDerivAt (markScale n • (fun w : ℂ ↦ w - a)) (markScale n • .id ℝ ℂ) z
    simpa only [id_eq] using
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).const_smul (markScale n)
  have hDiff : Differentiable ℝ (unitMarkBump : ℂ → ℝ) :=
    unitMarkBump.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd := ((hDiff (markRescale a n z)).hasFDerivAt.comp z hL).fderiv
  change ‖fderiv ℝ ((unitMarkBump : ℂ → ℝ) ∘ markRescale a n) z‖ ≤ _
  rw [hd]
  calc
    _ ≤ ‖fderiv ℝ (unitMarkBump : ℂ → ℝ) (markRescale a n z)‖ *
      ‖markScale n • ContinuousLinearMap.id ℝ ℂ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max C 0 * markScale n := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (markScale_pos n), ContinuousLinearMap.norm_id, mul_one]
      exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (markScale_pos n).le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [CompleteSpace E] in
private theorem exists_smooth_markCut_bound {f : ℂ → E} (hf : ContDiff ℝ 1 f)
    {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (hf₀ : f a = 0) :
    ∃ C : ℝ, ∀ (n : ℕ) (z : ℂ), z ∈ closedBall (0 : ℂ) 1 →
      ‖discMarkBump a n z • f z‖ ≤ C ∧
        ‖fderiv ℝ (fun w ↦ discMarkBump a n w • f w) z‖ ≤ C := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
    (hf.continuous_fderiv one_ne_zero).norm.continuousOn
  let B := max B₀ 0
  have hB₁ : 0 ≤ B := le_max_right _ _
  have hB (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ‖fderiv ℝ f z‖ ≤ B :=
    (hB₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  obtain ⟨K, hK, hK'⟩ := exists_markBump_derivative_bound
  refine ⟨B + K * B, fun n z hz ↦ ?_⟩
  let A := discMarkBump a n
  have hA (z : ℂ) : ‖A z‖ ≤ 1 := by
    change ‖unitMarkBump (markRescale a n z)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg unitMarkBump.nonneg]
    exact unitMarkBump.le_one
  have hB₂ : B ≤ B + K * B := le_add_of_nonneg_right (mul_nonneg hK hB₁)
  by_cases hx : ‖markRescale a n z‖ ≤ 1
  · have hScaled : markScale n * ‖z - a‖ ≤ 1 := by
      simpa only [markRescale, norm_smul, Real.norm_eq_abs, abs_of_pos (markScale_pos n)] using hx
    have hDist : ‖z - a‖ ≤ 1 :=
      (le_mul_of_one_le_left (norm_nonneg _) (markScale_le n)).trans hScaled
    have hval : ‖f z‖ ≤ B * ‖z - a‖ := by
      simpa only [hf₀, sub_zero] using (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hf.differentiable one_ne_zero x) hB ha hz
    have hAB : ‖A z • f z‖ ≤ B := by
      rw [norm_smul]
      calc
        _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
        _ ≤ B := by simpa only [one_mul, mul_one] using
          hval.trans (mul_le_mul_of_nonneg_left hDist hB₁)
    refine ⟨hAB.trans hB₂, ?_⟩
    rw [fderiv_fun_smul ((contDiff_discMarkBump a n).differentiable (by simp) z)
      (hf.differentiable one_ne_zero z)]
    apply (norm_add_le _ _).trans
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)).trans (by simpa using hB _ hz)
    · calc
        _ ≤ (K * markScale n) * (B * ‖z - a‖) :=
          mul_le_mul (hK' n a z) hval (norm_nonneg _) (mul_nonneg hK (markScale_pos n).le)
        _ = (K * B) * (markScale n * ‖z - a‖) := by ring
        _ ≤ K * B := by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hScaled (mul_nonneg hK hB₁)
  · have he := discMarkBump_eventually_zero_of_rescale a n (not_le.mp hx)
    have h : (fun w ↦ A w • f w) =ᶠ[𝓝 z] 0 := he.mono fun w hw ↦ by
      change A w = 0 at hw
      change A w • f w = 0
      rw [hw, zero_smul]
    have hV : A z • f z = 0 := by simpa only [Pi.zero_apply] using h.self_of_nhds
    have hD : fderiv ℝ (fun w ↦ A w • f w) z = 0 := by
      rw [h.fderiv_eq, fderiv_zero]
      exact Pi.zero_apply z
    change ‖A z • f z‖ ≤ _ ∧ ‖fderiv ℝ (fun w ↦ A w • f w) z‖ ≤ _
    rw [hV, hD, norm_zero, norm_zero]
    exact ⟨hB₁.trans hB₂, hB₁.trans hB₂⟩

private theorem tendsto_discLp_zero_of_uniform {F : Type} [NormedAddCommGroup F]
    {v : ℕ → DiscLp F p} {g : ℕ → ℂ → F} (hp : p ≠ ⊤)
    (hg : ∀ n, v n =ᵐ[discMeasure] g n)
    {C : ℝ} (hC : ∀ n, ∀ᵐ z ∂discMeasure, ‖g n z‖ ≤ C)
    (hZero : ∀ᵐ z ∂discMeasure, ∀ᶠ n in atTop, g n z = 0) :
    Tendsto v atTop (𝓝 0) := by
  let : IsFiniteMeasure discMeasure :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_ball_lt_top (μ := (volume : Measure ℂ)))⟩
  have hmeas (n : ℕ) : AEStronglyMeasurable (g n) discMeasure :=
    (Lp.aestronglyMeasurable (v n)).congr (hg n)
  have hBound : ∀ᶠ n in (atTop : Filter ℕ), ∀ᵐ z ∂discMeasure, ‖g n z - (0 : F)‖ₑ ≤
      (1 : ℝ≥0) * ‖C‖ₑ := Filter.Eventually.of_forall fun n ↦ (hC n).mono fun z hz ↦ by
    simp only [sub_zero, ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le]
    exact hz.trans (le_abs_self _)
  have hlim : ∀ᵐ z ∂discMeasure, Tendsto (fun n ↦ g n z) atTop (𝓝 (0 : F)) := by
    filter_upwards [hZero] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    exact hn.symm
  have he := tendsto_eLpNorm_sub_of_ae_tendsto (g := (0 : ℂ → F)) hp
    (Filter.Eventually.of_forall hmeas) (memLp_const (p := p) C) hBound hlim
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v 0).2
  apply he.congr
  intro n
  exact eLpNorm_congr_ae ((hg n).sub (Lp.coeFn_zero F p discMeasure)).symm

/-- The disc graph norms of the smooth pieces removed at the mark tend to zero.
The field vanishes at the mark, so the derivative of the shrinking cutoff is
uniformly bounded after multiplication by this field. -/
theorem tendsto_discW1p_discMarkBump_zero (hp : p ≠ ⊤)
    {f : ℂ → E} (hf : ContDiff ℝ 1 f) {a : Circle} (hfa : f a = 0)
    (u : ℕ → DiscW1p E p)
    (hu : ∀ n, valueL (u n) =ᵐ[discMeasure] (fun z ↦ discMarkBump a n z • f z) ∧
      derivativeL (u n) =ᵐ[discMeasure] fderiv ℝ (fun z ↦ discMarkBump a n z • f z)) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_smooth_markCut_bound hf (show (a : ℂ) ∈ closedBall 0 1 by simp) hfa
  have hU : ∀ᵐ (z : ℂ) ∂discMeasure, z ≠ (a : ℂ) := (ae_restrict_mem disc.isOpen.measurableSet).mono
    fun z hz h ↦ by subst z; simp at hz
  have hv := tendsto_discLp_zero_of_uniform hp (fun n ↦ (hu n).1)
    (fun n ↦ (ae_restrict_mem disc.isOpen.measurableSet).mono
      fun z hz ↦ (hC n z (ball_subset_closedBall hz)).1)
    (hU.mono fun z hz ↦ (discMarkBump_eventually_locally_zero a hz).mono fun n hn ↦ by
      rw [hn.self_of_nhds, Pi.zero_apply, zero_smul])
  have hd := tendsto_discLp_zero_of_uniform hp (fun n ↦ (hu n).2)
    (fun n ↦ (ae_restrict_mem disc.isOpen.measurableSet).mono
      fun z hz ↦ (hC n z (ball_subset_closedBall hz)).2)
    (hU.mono fun z hz ↦ (discMarkBump_eventually_locally_zero a hz).mono fun n hn ↦ by
      have he : (fun w ↦ discMarkBump a n w • f w) =ᶠ[𝓝 z] 0 := hn.mono fun w hw ↦ by
        change discMarkBump a n w • f w = (0 : E)
        change discMarkBump a n w = 0 at hw
        rw [hw, zero_smul]
      rw [he.fderiv_eq, fderiv_zero]
      rw [Pi.zero_apply])
  have hNorm : Tendsto (fun n ↦ ‖valueL (u n)‖ + ‖derivativeL (u n)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, add_zero] using hv.norm.add hd.norm
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hNorm
  intro n
  simpa only [valueL, derivativeL, WeakDerivStep.prevL_apply, WeakDerivStep.weakFDerivL_apply] using
    WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv (ContinuousLinearMap.id ℝ (DiscLp E p)) (u n)

end JainFirst.DiscSobolev
