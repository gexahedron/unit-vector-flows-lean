module

public import JainFirst.StripBubbleLocalMass
import all JainFirst.StableExtraction3PlaneRescaling
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Signed native boundary rescalings pay the original local mass.
Fatou applies on the actual half-plane, whose edge is null, and the
Jacobian is the square of either sign of the normalization scale. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- A signed affine rescaling inherits the original mass bound on each
source region. Almost-everywhere convergence suffices, allowing the
closed half-plane without a spurious assumption on the diameter. -/
theorem rescaled_signed_window_mass_le
    {e : ℕ → ℂ → ℝ} (he : ∀ n, Integrable (e n))
    (he₀ : ∀ n z, 0 ≤ e n z)
    {U : Set ℂ} (hU : MeasurableSet U)
    {S : Set ℂ} (hS : MeasurableSet S)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, ε n ≠ 0)
    (hInside : ∀ᵐ z ∂volume.restrict S, ∀ᶠ n in atTop, StableExtraction.planeRescale (c n) (ε n) z ∈ U)
    {b : ℂ → ℝ} (hb : AEStronglyMeasurable b (volume.restrict S))
    (hb₀ : ∀ᵐ z ∂volume.restrict S, 0 ≤ b z)
    (hLim : ∀ᵐ z ∂volume.restrict S, Tendsto (fun n ↦ ε n ^ 2 * e n (StableExtraction.planeRescale (c n) (ε n) z))
      atTop (𝓝 (b z)))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, e n z) ≤ A) :
    IntegrableOn b S ∧ ∫ z in S, b z ≤ A := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let a (n : ℕ) := U.indicator (e n)
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal (ε n ^ 2 * a n (g n z))
  have ha (n : ℕ) : Integrable (a n) := (he n).indicator hU
  have ha₀ (n : ℕ) (z : ℂ) : 0 ≤ a n z :=
    indicator_nonneg (s := U) (fun z _ ↦ he₀ n z) z
  have hMeas (n : ℕ) : AEMeasurable (f n) (volume.restrict S) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul
      ((ha n).aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_add_smul volume (c n) (hε n))))).mono_measure
      Measure.restrict_le_self
  have hLim' : ∀ᵐ z ∂volume.restrict S, Tendsto (fun n ↦ f n z) atTop (𝓝 (ENNReal.ofReal (b z))) := by
    filter_upwards [hInside,hLim] with z hzi hzL
    apply (ENNReal.tendsto_ofReal hzL).congr'
    filter_upwards [hzi] with n hn
    rw [show f n z = ENNReal.ofReal (ε n ^ 2 * U.indicator (e n) (g n z)) from rfl,
      indicator_of_mem hn]
  have hBound : ∀ᶠ n in atTop, (∫⁻ z in S, f n z) ≤ ENNReal.ofReal A := by
    filter_upwards [hA] with n hn
    have hChange := lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z (_ : z ∈ S) ↦
        (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt)
      hS
      (show InjOn (g n) S from fun _ _ _ _ h ↦
        smul_right_injective ℂ (hε n) (add_left_cancel h))
      (fun z ↦ ENNReal.ofReal (a n z))
    have hEq : (∫⁻ z in S, f n z) = ∫⁻ z in g n '' S, ENNReal.ofReal (a n z) := by
      rw [hChange]
      apply lintegral_congr
      intro z
      simp only [f,g,(StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
        ← ofReal_norm,norm_real,Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs,ENNReal.ofReal_mul (sq_nonneg _)]
    calc
      _ = _ := hEq
      _ ≤ ∫⁻ z, ENNReal.ofReal (a n z) := by
        simpa only [setLIntegral_univ] using lintegral_mono_set
          (f := fun z ↦ ENNReal.ofReal (a n z)) (subset_univ (g n '' S))
      _ = ENNReal.ofReal (∫ z in U, e n z) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (ha n) (Eventually.of_forall (ha₀ n)),
          show (∫ z, a n z) = _ from integral_indicator hU]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hn
  have hArea : (∫⁻ z in S, ENNReal.ofReal (b z)) ≤ ENNReal.ofReal A := by
    calc
      _ = ∫⁻ z in S, liminf (fun n ↦ f n z) atTop :=
        lintegral_congr_ae (hLim'.mono fun _ hz ↦ hz.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ z in S, f n z) atTop := lintegral_liminf_le' hMeas
      _ ≤ _ := liminf_le_of_le (isBoundedUnder_of ⟨0,fun _ ↦ bot_le⟩) fun B hB ↦ by
        obtain ⟨n,hn,hn'⟩ := (hBound.and hB).exists
        exact hn'.trans hn
  have hbInt : IntegrableOn b S := (lintegral_ofReal_ne_top_iff_integrable hb
    hb₀).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hArea)
  have hA₀ : 0 ≤ A := by
    obtain ⟨n,hn⟩ := hA.exists
    exact (setIntegral_nonneg hU (fun z _ ↦ he₀ n z)).trans hn
  refine ⟨hbInt,?_⟩
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  rwa [← ofReal_integral_eq_lintegral_ofReal hbInt hb₀,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hb₀),ENNReal.toReal_ofReal hA₀] at hi

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.rescaled_signed_window_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.rescaled_signed_window_mass_le
