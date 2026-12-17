module

public import JainFirst.StripBubble4Sphere
import all JainFirst.StripBubble2Separation
import all JainFirst.StableExtraction3PlaneRescaling
import all JainFirst.LagrangianBoundaryEnergy
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local native mass of rescaled sphere limits

The density of a normalization is truncated to the original measurable
region. Pointwise eventual containment retains the full limit density.
Fatou's inequality then pays for the plane using that region's mass.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- The ordinary local native mass bounds the plane area if each point in the
normalization eventually lies in the accounting window and in the open strip. -/
theorem lintegral_rescaled_native_plane_le_of_local_mass
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    {U : Set ℂ} (hU : MeasurableSet U)
    (hinside : ∀ z, ∀ᶠ n in atTop,
      c n + ε n • z ∈ U ∧ (c n + ε n • z).im ∈ Ioo (0 : ℝ) 1)
    {v : ℂ → M}
    (hval : ∀ z, Tendsto (fun n ↦ (u n).complexMap (c n + ε n • z))
      atTop (𝓝 (v z)))
    (hC1 : ∀ z a, Tendsto (fun n ↦
      (⟨(u n).complexMap (c n + ε n • z),
        mfderiv 𝓘(ℝ, ℂ) I ((u n).complexMap ∘
          StableExtraction.planeRescale (c n) (ε n)) z a⟩ : TangentBundle I M))
      atTop (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℂ) I v z a⟩))
    {A : ℝ} (hA : ∀ᶠ n in atTop, ∫ z in U, (u n).complexDensity z ≤ A) :
    (∫⁻ z, ENNReal.ofReal (boundaryAreaDensity form v univ z)) ≤ ENNReal.ofReal A := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let a (n : ℕ) := U.indicator (u n).complexDensity
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal (ε n ^ 2 * a n (g n z))
  have ha (n : ℕ) : Integrable (a n) := (u n).integrable_complexDensity.indicator hU
  have hmeas (n : ℕ) : AEMeasurable (f n) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul
      ((ha n).aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_add_smul volume (c n) (hε n).ne')))
  have hlim (z : ℂ) : Tendsto (fun n ↦ f n z) atTop
      (𝓝 (ENNReal.ofReal (boundaryAreaDensity form v univ z))) := by
    have h := (form.isSmoothForm.of_le (by simp)).tendsto_apply (hval z)
      (v := fun n ↦ ![mfderiv 𝓘(ℝ, ℂ) I ((u n).complexMap ∘ g n) z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) I ((u n).complexMap ∘ g n) z Complex.I])
      (v₀ := ![mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) I v z Complex.I])
      (fun j ↦ by fin_cases j <;> exact hC1 z _)
    have hdensity : Tendsto (fun n ↦ boundaryAreaDensity form
        ((u n).complexMap ∘ g n) univ z) atTop
          (𝓝 (boundaryAreaDensity form v univ z)) := by
      simpa only [boundaryAreaDensity, mfderivWithin_univ, SmoothBundleForm.eval₂_apply] using h
    apply (ENNReal.tendsto_ofReal hdensity).congr'
    filter_upwards [hinside z] with n hn
    have hdu := (((u n).complexMap_smoothOn (Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
      Subset.rfl).contMDiffAt ((isOpen_Ioo.preimage continuous_im).mem_nhds hn.2))
      |>.mdifferentiableAt (by simp)
    have heq := StableExtraction.boundaryAreaDensity_comp_complex form
      uniqueDiffWithinAt_univ (mapsTo_univ (g n) univ)
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt
      hdu.mdifferentiableWithinAt
    have hlocal : a n (g n z) = (u n).complexDensity (g n z) :=
      indicator_of_mem hn.1 _
    rw [(StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
      norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      (u n).complexMap_areaDensity hH (z := g n z) hn.2, ← hlocal] at heq
    exact congrArg ENNReal.ofReal heq
  have hbound : ∀ᶠ n in atTop, (∫⁻ z, f n z) ≤ ENNReal.ofReal A := by
    filter_upwards [hA] with n hn
    have hchange := lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z (_ : z ∈ univ) ↦
        (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt)
      MeasurableSet.univ
      (show InjOn (g n) univ from fun x _ y _ h ↦
        smul_right_injective ℂ (hε n).ne' (add_left_cancel h))
      (fun z ↦ ENNReal.ofReal (a n z))
    have heq : (∫⁻ z, f n z) = ∫⁻ z in g n '' univ, ENNReal.ofReal (a n z) := by
      rw [hchange, setLIntegral_univ]
      apply lintegral_congr
      intro z
      simp only [f, g, (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
        ← ofReal_norm, norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
    have ha0 (z : ℂ) : 0 ≤ a n z := by
      exact indicator_nonneg (s := U) (fun z _ ↦ (u n).complexDensity_nonneg z) z
    calc
      _ = _ := heq
      _ ≤ ∫⁻ z, ENNReal.ofReal (a n z) := by
        simpa only [setLIntegral_univ] using lintegral_mono_set
          (f := fun z ↦ ENNReal.ofReal (a n z)) (subset_univ (g n '' univ))
      _ = ENNReal.ofReal (∫ z in U, (u n).complexDensity z) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (ha n) (Eventually.of_forall ha0),
          show (∫ z, a n z) = _ from integral_indicator hU]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hn
  calc
    _ = ∫⁻ z, liminf (fun n ↦ f n z) atTop :=
      lintegral_congr fun z ↦ (hlim z).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ z, f n z) atTop := lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_le (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩) fun b hb ↦ by
      obtain ⟨n, hn, hb⟩ := (hbound.and hb).exists
      exact hb.trans hn

end JainFirst.StripCompactness
