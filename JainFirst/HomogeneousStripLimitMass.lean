module

public import JainFirst.HomogeneousStripInteriorJets
public import JainFirst.StripBubbleAccounting
public import JainFirst.LagrangianBoundaryEnergy
import all JainFirst.StripBubble3Plane
import all JainFirst.StripBubble3Tangent
import all JainFirst.StableExtraction3Source

/-!
# Actual local area of the punctured native strip limit

Canonical first jets determine the ordinary area on the smooth locus. The
same original accounting region may be used before and after taking the
limit, including all points of a punctured strip interior.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- Native density tends pointwise to the smooth limit's actual area density.
On every measurable portion of the smooth locus the corresponding eventual
native mass bound is also a finite area bound for the limit. -/
theorem homogeneousStrip_limit_local_mass
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩS : Ω ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
    {v : ℂ → M} (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v Ω)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop Ω)
    (hjets : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt I p ∘ v)) atTop
        (Ω ∩ v ⁻¹' (extChartAt I p).source)) :
    (∀ z ∈ Ω, Tendsto (fun n ↦ (u n).complexDensity z) atTop
      (𝓝 (boundaryAreaDensity form v univ z))) ∧
    ∀ {U : Set ℂ}, MeasurableSet U → U ⊆ Ω → ∀ {A : ℝ},
      (∀ᶠ n in atTop, ∫ z in U, (u n).complexDensity z ≤ A) →
      IntegrableOn (boundaryAreaDensity form v univ) U ∧
        (∫ z in U, boundaryAreaDensity form v univ z) ≤ A := by
  let g := boundaryAreaDensity form v univ
  have ht (z : ℂ) (hz : z ∈ Ω) :
      Tendsto (fun n ↦ (u n).complexDensity z) atTop (𝓝 (g z)) := by
    let p := v z
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) I v z :=
      (hv.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
    have humd (n : ℕ) : MDifferentiableAt 𝓘(ℝ, ℂ) I (u n).complexMap z :=
      (((u n).complexMap_smoothOn hΩS).contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
    have hder := (HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
      (hjets p)).tendsto_at (show z ∈ Ω ∩ v ⁻¹' (extChartAt I p).source from
        ⟨hz, mem_extChartAt_source p⟩)
    have hvalue := hval.tendsto_at hz
    have hC1 (a : ℂ) := tendsto_tangent_of_chart_derivatives
      (Eventually.of_forall humd) hmd hvalue hder a
    have h := (form.isSmoothForm.of_le (by simp)).tendsto_apply
      hvalue (v := fun n ↦
        ![mfderiv 𝓘(ℝ, ℂ) I (u n).complexMap z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) I (u n).complexMap z Complex.I])
      (v₀ := ![mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) I v z Complex.I])
      (fun j ↦ by fin_cases j <;> exact hC1 _)
    have ha : Tendsto (fun n ↦ boundaryAreaDensity form (u n).complexMap univ z)
        atTop (𝓝 (g z)) := by
      simpa only [g, boundaryAreaDensity, mfderivWithin_univ, SmoothBundleForm.eval₂_apply] using h
    exact ha.congr (fun n ↦ (u n).complexMap_areaDensity hH (hΩS hz))
  refine ⟨ht, ?_⟩
  intro U hU hUΩ A hA
  have hnonneg : ∀ z ∈ U, 0 ≤ g z :=
    fun z hz ↦ ge_of_tendsto (ht z (hUΩ hz)) (Eventually.of_forall fun n ↦
      (u n).complexDensity_nonneg z)
  have hcont : ContinuousOn g Ω :=
    (StableExtraction.continuousOn_boundaryAreaDensity form
      hΩ.uniqueDiffOn (hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).congr fun z hz ↦ by
        simp only [g, boundaryAreaDensity,
          mfderivWithin_of_mem_nhds (hΩ.mem_nhds hz), mfderivWithin_univ]
  let e (n : ℕ) (z : ℂ) := ENNReal.ofReal ((u n).complexDensity z)
  have hmeas (n : ℕ) : AEMeasurable (e n) (volume.restrict U) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((u n).integrable_complexDensity.aemeasurable.mono_measure Measure.restrict_le_self)
  have hbound : ∀ᶠ n in atTop, (∫⁻ z in U, e n z) ≤ ENNReal.ofReal A := by
    filter_upwards [hA] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (u n).integrable_complexDensity.integrableOn
      (Eventually.of_forall (u n).complexDensity_nonneg)]
    exact ENNReal.ofReal_le_ofReal hn
  have hfatou : (∫⁻ z in U, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal A := by
    calc
      _ = ∫⁻ z in U, liminf (fun n ↦ e n z) atTop := lintegral_congr_ae
        (ae_restrict_of_forall_mem hU fun z hz ↦
          (ENNReal.tendsto_ofReal (ht z (hUΩ hz))).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ z in U, e n z) atTop := lintegral_liminf_le' hmeas
      _ ≤ _ := liminf_le_of_le (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩) fun b hb ↦ by
        obtain ⟨n, hn, hb⟩ := (hbound.and hb).exists
        exact hb.trans hn
  have hn : 0 ≤ᵐ[volume.restrict U] g := ae_restrict_of_forall_mem hU hnonneg
  have hi : IntegrableOn g U := (lintegral_ofReal_ne_top_iff_integrable
    ((hcont.mono hUΩ).aestronglyMeasurable hU) hn).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  refine ⟨hi, ?_⟩
  obtain ⟨n, hnA⟩ := hA.exists
  have hA0 : 0 ≤ A := (setIntegral_nonneg hU fun z _ ↦ (u n).complexDensity_nonneg z).trans hnA
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hA0).1 hfatou

end JainFirst.Floer
