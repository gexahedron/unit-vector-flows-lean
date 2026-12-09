module

public import JainFirst.StripBubbleLocalMass
public import JainFirst.StableExtractionAreaConvergence
import all JainFirst.StableExtraction3PlaneRescaling
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! An almost-everywhere version of exact affine mass passage. The
collapsed origin (and no artificial putative smooth limit there) is
irrelevant to the Fatou integral. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- A genuine affine plane rescaling inherits the eventual mass bound of
the original source window. Only the actual densities enter the Fatou step. -/
theorem rescaled_interior_neck_mass_le_ae
    {e : ℕ → ℂ → ℝ} (he : ∀ n, Integrable (e n))
    (he₀ : ∀ n z, 0 ≤ e n z)
    {U : Set ℂ} (hU : MeasurableSet U)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hInside : ∀ᵐ z : ℂ ∂volume, ∀ᶠ n in atTop, StableExtraction.planeRescale (c n) (ε n) z ∈ U)
    {b : ℂ → ℝ} (hb : AEStronglyMeasurable b) (hb₀ : ∀ z, 0 ≤ b z)
    (hLim : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ ε n ^ 2 * e n (StableExtraction.planeRescale (c n) (ε n) z))
      atTop (𝓝 (b z)))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, e n z) ≤ A) :
    Integrable b ∧ ∫ z, b z ≤ A := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let a (n : ℕ) := U.indicator (e n)
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal (ε n ^ 2 * a n (g n z))
  have ha (n : ℕ) : Integrable (a n) := (he n).indicator hU
  have ha₀ (n : ℕ) (z : ℂ) : 0 ≤ a n z :=
    indicator_nonneg (s := U) (fun z _ ↦ he₀ n z) z
  have hMeas (n : ℕ) : AEMeasurable (f n) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul
      ((ha n).aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_add_smul volume (c n) (hε n).ne')))
  have hLim' : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ f n z) atTop (𝓝 (ENNReal.ofReal (b z))) := by
    filter_upwards [hLim,hInside] with z hz hzin
    apply (ENNReal.tendsto_ofReal hz).congr'
    filter_upwards [hzin] with n hn
    rw [show f n z = ENNReal.ofReal (ε n ^ 2 * U.indicator (e n) (g n z)) from rfl,
      indicator_of_mem hn]
  have hBound : ∀ᶠ n in atTop, (∫⁻ z, f n z) ≤ ENNReal.ofReal A := by
    filter_upwards [hA] with n hn
    have hChange := lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z (_ : z ∈ univ) ↦
        (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt)
      MeasurableSet.univ
      (show InjOn (g n) univ from fun _ _ _ _ h ↦
        smul_right_injective ℂ (hε n).ne' (add_left_cancel h))
      (fun z ↦ ENNReal.ofReal (a n z))
    have hEq : (∫⁻ z, f n z) = ∫⁻ z in g n '' univ, ENNReal.ofReal (a n z) := by
      rw [hChange, setLIntegral_univ]
      apply lintegral_congr
      intro z
      simp only [f,g,(StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
        ← ofReal_norm,norm_real,Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs,ENNReal.ofReal_mul (sq_nonneg _)]
    calc
      _ = _ := hEq
      _ ≤ ∫⁻ z, ENNReal.ofReal (a n z) := by
        simpa only [setLIntegral_univ] using lintegral_mono_set
          (f := fun z ↦ ENNReal.ofReal (a n z)) (subset_univ (g n '' univ))
      _ = ENNReal.ofReal (∫ z in U, e n z) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (ha n) (Eventually.of_forall (ha₀ n)),
          show (∫ z, a n z) = _ from integral_indicator hU]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hn
  have hArea : (∫⁻ z, ENNReal.ofReal (b z)) ≤ ENNReal.ofReal A := by
    calc
      _ = ∫⁻ z, liminf (fun n ↦ f n z) atTop :=
        lintegral_congr_ae (hLim'.mono fun z hz ↦ hz.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ z, f n z) atTop := lintegral_liminf_le' hMeas
      _ ≤ _ := liminf_le_of_le (isBoundedUnder_of ⟨0,fun _ ↦ bot_le⟩) fun B hB ↦ by
        obtain ⟨n,hn,hn'⟩ := (hBound.and hB).exists
        exact hn'.trans hn
  have hbInt : Integrable b := (lintegral_ofReal_ne_top_iff_integrable hb
    (Eventually.of_forall hb₀)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hArea)
  have hA₀ : 0 ≤ A := by
    obtain ⟨n,hn⟩ := hA.exists
    exact (setIntegral_nonneg hU (fun z _ ↦ he₀ n z)).trans hn
  refine ⟨hbInt,?_⟩
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  rwa [← ofReal_integral_eq_lintegral_ofReal hbInt (Eventually.of_forall hb₀),
    ENNReal.toReal_ofReal (integral_nonneg hb₀),ENNReal.toReal_ofReal hA₀] at hi

/-- Positive original mass on a compact window survives genuine
locally uniform density convergence. The lower bound is not a reverse
Fatou inequality. -/
theorem interior_neck_limit_mass_ge_of_locallyUniformlyOn
    {S Q : Set ℂ} (hQ : IsCompact Q) (hQS : Q ⊆ S)
    {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (volume.restrict Q))
    (hg : ContinuousOn g S) (hConv : TendstoLocallyUniformlyOn f g atTop S)
    {δ : ℝ} (hMass : ∀ᶠ n in atTop, δ ≤ ∫ z in Q, f n z) :
    δ ≤ ∫ z in Q, g z := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).1 (hConv.mono hQS)
  obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn (hg.mono hQS)
  have hc : Tendsto (fun n ↦ ∫ z in Q, f n z) atTop (𝓝 (∫ z in Q, g z)) := by
    refine tendsto_integral_filter_of_norm_le_const hf ⟨C+1,?_⟩ ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn
      refine ae_restrict_of_forall_mem hQ.measurableSet fun z hz ↦ ?_
      have h := hn z hz
      rw [dist_comm,dist_eq_norm] at h
      linarith [norm_le_norm_add_norm_sub' (f n z) (g z),hC z hz]
    · exact ae_restrict_of_forall_mem hQ.measurableSet fun z hz ↦ hConv.tendsto_at (hQS hz)
  exact ge_of_tendsto hc hMass

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.rescaled_interior_neck_mass_le_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.rescaled_interior_neck_mass_le_ae

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_neck_limit_mass_ge_of_locallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_neck_limit_mass_ge_of_locallyUniformlyOn
