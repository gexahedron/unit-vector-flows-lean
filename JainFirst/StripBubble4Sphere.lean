module

public import JainFirst.StripBubble4Plane
public import JainFirst.StripBubble3Sphere
import all JainFirst.StripBubble4Plane
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripBubble3ManifoldJets
import all JainFirst.StripBubble2Separation
import all JainFirst.StableExtraction3PlaneRescaling
import all JainFirst.StableExtraction3Source
import all JainFirst.StripCompactnessRescaling
import all JainFirst.LagrangianBoundaryEnergy
import all Mathlib.Analysis.Complex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spheres at infinite rescaled distance from both closed edges

The attaching point can lie on an edge. Expanding interior windows suffice for
the equation and normalization to pass to the constructed plane. Fatou's lemma
applies to the nonnegative, zero-extended native densities, so its area is bounded
without extending the strip equation through either edge.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  [Iₘ.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold Iₘ ∞ M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm Iₘ M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

omit [FiniteDimensional ℝ E] [Iₘ.Boundaryless] [CompactSpace M] in
private theorem lintegral_native_plane_limit_le
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hinside : ∀ z, ∀ᶠ n in atTop, (c n + ε n • z).im ∈ Ioo (0 : ℝ) 1)
    {v : ℂ → M}
    (hval : ∀ z, Tendsto (fun n ↦ (u n).complexMap (c n + ε n • z))
      atTop (𝓝 (v z)))
    (hC1 : ∀ z a, Tendsto (fun n ↦
      (⟨(u n).complexMap (c n + ε n • z),
        mfderiv 𝓘(ℝ, ℂ) Iₘ ((u n).complexMap ∘
          StableExtraction.planeRescale (c n) (ε n)) z a⟩ : TangentBundle Iₘ M))
      atTop (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z a⟩))
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    (∫⁻ z, ENNReal.ofReal (boundaryAreaDensity form v univ z)) ≤ ENNReal.ofReal A := by
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal (ε n ^ 2 * (u n).complexDensity (g n z))
  have hmeas (n : ℕ) : AEMeasurable (f n) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul
      ((u n).integrable_complexDensity.aemeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_add_smul volume (c n) (hε n).ne')))
  have hlim (z : ℂ) : Tendsto (fun n ↦ f n z) atTop
      (𝓝 (ENNReal.ofReal (boundaryAreaDensity form v univ z))) := by
    have h := (form.isSmoothForm.of_le (by simp)).tendsto_apply (hval z)
      (v := fun n ↦ ![mfderiv 𝓘(ℝ, ℂ) Iₘ ((u n).complexMap ∘ g n) z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) Iₘ ((u n).complexMap ∘ g n) z Complex.I])
      (v₀ := ![mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) Iₘ v z Complex.I])
      (fun j ↦ by fin_cases j <;> exact hC1 z _)
    have hdensity : Tendsto (fun n ↦ boundaryAreaDensity form
        ((u n).complexMap ∘ g n) univ z) atTop
          (𝓝 (boundaryAreaDensity form v univ z)) := by
      simpa only [boundaryAreaDensity, mfderivWithin_univ,
        SmoothBundleForm.eval₂_apply] using h
    apply (ENNReal.tendsto_ofReal hdensity).congr'
    filter_upwards [hinside z] with n hn
    have hdu := (((u n).complexMap_smoothOn (Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
      Subset.rfl).contMDiffAt ((isOpen_Ioo.preimage continuous_im).mem_nhds hn))
      |>.mdifferentiableAt (by simp)
    have heq := StableExtraction.boundaryAreaDensity_comp_complex form
      (uniqueDiffWithinAt_univ) (mapsTo_univ (g n) univ)
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt
      hdu.mdifferentiableWithinAt
    have ha := (u n).complexMap_areaDensity hH (z := g n z) hn
    rw [(StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
      norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      ha] at heq
    exact congrArg ENNReal.ofReal heq
  have hbound (n : ℕ) : (∫⁻ z, f n z) ≤ ENNReal.ofReal A := by
    have hchange := lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z (_ : z ∈ univ) ↦
        (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).differentiableAt)
      MeasurableSet.univ
      (show InjOn (g n) univ from fun x _ y _ h ↦
        smul_right_injective ℂ (hε n).ne' (add_left_cancel h))
      (fun z ↦ ENNReal.ofReal ((u n).complexDensity z))
    have heq : (∫⁻ z, f n z) =
        ∫⁻ z in g n '' univ, ENNReal.ofReal ((u n).complexDensity z) := by
      rw [hchange, setLIntegral_univ]
      apply lintegral_congr
      intro z
      simp only [f, g, (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) z).deriv,
        ← ofReal_norm, norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
    calc
      _ = _ := heq
      _ ≤ ∫⁻ z, ENNReal.ofReal ((u n).complexDensity z) := by
        simpa only [setLIntegral_univ] using
          (lintegral_mono_set (f := fun z ↦ ENNReal.ofReal ((u n).complexDensity z))
            (subset_univ (g n '' univ)))
      _ = ENNReal.ofReal (u n).energy := by
        rw [← ofReal_integral_eq_lintegral_ofReal (u n).integrable_complexDensity
          (Eventually.of_forall (u n).complexDensity_nonneg), (u n).integral_complexDensity]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hA n)
  calc
    _ = ∫⁻ z, liminf (fun n ↦ f n z) atTop :=
      lintegral_congr fun z ↦ (hlim z).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ z, f n z) atTop := lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_le (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩) fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hbound n)

/-- The normalized infinite-distance native branch produces a nonconstant sphere
of area at most the original energy bound, even when its attaching point is on
an edge. Neither a limiting map nor C¹ convergence is an input. -/
theorem exists_sphere_of_native_infinite_boundary_distances
    (hω : form.IsSymplectic) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ s : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth z₀.im),
      (∃ x y, s.val x ≠ s.val y) ∧ s.area form ≤ A := by
  obtain ⟨σ, v, hσ, hv, hval, hC1, hjets⟩ :=
    exists_C1_native_plane_of_infinite_boundary_distances he he' u hH hc hb ht hε hε₀ hR
      (hscale.mono fun _ hn ↦ hn.2)
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  let J := D.complexStructure.freezeSmooth z₀.im
  have hwindow (r : ℝ) : ∀ᶠ n in atTop, MapsTo (g n) (closedBall 0 r)
      {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} :=
    eventually_mapsTo_open_strip_of_distances hε hb ht r
  have hu (z : ℂ) : ∀ᶠ n in atTop, MDifferentiableAt 𝓘(ℝ, ℂ) Iₘ (w (σ n)) z := by
    filter_upwards [hσ.tendsto_atTop.eventually (hwindow (‖z‖ + 1))] with n hn
    have hz : z ∈ ball 0 (‖z‖ + 1) := mem_ball_zero_iff.2 (lt_add_one _)
    have hm : MapsTo (g (σ n)) (ball 0 (‖z‖ + 1)) complexStrip :=
      fun z hz ↦ Ioo_subset_Icc_self (hn (ball_subset_closedBall hz))
    have hg := (StableExtraction.contDiff_planeRescale (c (σ n)) (ε (σ n))).contMDiff
    exact (((u (σ n)).complexMap_smooth.comp hg.contMDiffOn hm).contMDiffAt
      (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hvval (z : ℂ) : Tendsto (fun n ↦ w (σ n) z) atTop (𝓝 (v z)) :=
    he.isInducing.tendsto_nhds_iff.2
      ((tendstoLocallyUniformlyOn_univ.2 hval).tendsto_at (mem_univ z))
  have hn : ∀ᶠ n in atTop, ‖fderiv ℝ (e ∘ w n) 0‖ = 1 := by
    filter_upwards [hscale, hwindow 1] with n hn hmn
    have hm : MapsTo (g n) (ball 0 1) complexStrip :=
      fun z hz ↦ Ioo_subset_Icc_self (hmn (ball_subset_closedBall hz))
    have hd := StableExtraction.norm_fderivWithin_comp_complex
      (isOpen_ball.uniqueDiffOn (0 : ℂ) (mem_ball_self one_pos)) hm
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) 0).differentiableAt
      ((contMDiffOn_iff_contDiffOn.1
        (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)).differentiableOn
          (by simp) _ (hm (mem_ball_self one_pos)))
    rw [fderivWithin_of_mem_nhds (ball_mem_nhds _ one_pos),
      (StableExtraction.hasDerivAt_planeRescale (c n) (ε n) 0).deriv,
      norm_real, Real.norm_eq_abs, abs_of_pos (hε n)] at hd
    change ‖fderiv ℝ ((e ∘ (u n).complexMap) ∘ g n) 0‖ = 1
    rw [hd]
    simpa only [g, StableExtraction.planeRescale, smul_zero, add_zero, mul_comm] using hn.1
  have hder := tendsto_comp_fderiv_of_chart_derivatives he'.contMDiff (hu 0)
    (hv.mdifferentiable (by simp) 0) (hvval 0)
    ((HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
      (hjets (v 0) 1)).tendsto_at (mem_extChartAt_source (v 0)))
  have hnorm : ‖fderiv ℝ (e ∘ v) 0‖ = 1 := tendsto_nhds_unique hder.norm
    (tendsto_const_nhds.congr' ((hσ.tendsto_atTop.eventually hn).mono fun _ h ↦ h.symm))
  have hnc : ∃ x y, v x ≠ v y := by
    by_contra! hconst
    have heq : e ∘ v = fun _ ↦ e (v 0) := funext fun x ↦ congrArg e (hconst x 0)
    rw [heq, fderiv_const_apply, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hcr (z : ℂ) : mfderiv 𝓘(ℝ, ℂ) Iₘ v z Complex.I =
      J (v z) (mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ)) := by
    let p := v z
    let χ := extChartAt Iₘ p
    have hp : v z ∈ χ.source := mem_extChartAt_source p
    have hd := (HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
      (hjets p 1)).tendsto_at hp
    have hχval := ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hp)).tendsto.comp (hvval z)
    have hcJ := tendstoContDiffAt_native_structure_rescaling D
      (continuous_im.tendsto z₀ |>.comp hc) hε₀ p 0 (z, χ (v z)) (χ.map_source hp)
    have hcJ' : TendstoContDiffAt ℝ 0
        (fun n (q : ℂ × E) ↦ (D.complexStructure.freezeSmooth (g n q.1).im).inChart p q.2)
        (fun q : ℂ × E ↦ J.inChart p q.2) atTop (z, χ (v z)) := by
      simpa only [J, g, StableExtraction.planeRescale, add_im, real_smul, mul_im,
        ofReal_re, ofReal_im, zero_mul, add_zero,
        ← native_structure_inChart_eq_frozen, Function.comp_def] using hcJ
    have hcoeff := hcJ'.tendsto.comp
      (hσ.tendsto_atTop.prodMk (tendsto_const_nhds.prodMk_nhds hχval))
    have hceq : ∀ᶠ n in atTop, fderiv ℝ (χ ∘ w (σ n)) z Complex.I =
        (D.complexStructure.freezeSmooth (g (σ n) z).im).inChart p (χ (w (σ n) z))
          (fderiv ℝ (χ ∘ w (σ n)) z 1) := by
      filter_upwards [hu z, (hvval z).eventually ((isOpen_extChartAt_source p).mem_nhds hp),
        hσ.tendsto_atTop.eventually (hwindow (‖z‖ + 1))] with n hn hnp hmn
      have hz : z ∈ ball 0 (‖z‖ + 1) := mem_ball_zero_iff.2 (lt_add_one _)
      have hm : MapsTo (g (σ n)) (ball 0 (‖z‖ + 1)) complexStrip :=
        fun z hz ↦ Ioo_subset_Icc_self (hmn (ball_subset_closedBall hz))
      have heq := (u (σ n)).complexMap_comp_equationWithin hH hz
        (isOpen_ball.uniqueDiffOn z hz) hm
        (StableExtraction.hasDerivAt_planeRescale (c (σ n)) (ε (σ n)) z).differentiableAt
      rw [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] at heq
      simpa only [fderivWithin_univ, mfderivWithin_univ] using
        HigherConvergence.extChart_cauchyRiemann uniqueDiffWithinAt_univ
          hn.mdifferentiableWithinAt hnp
          (D.complexStructure.freezeSmooth (g (σ n) z).im)
          (by simpa only [w, mfderivWithin_univ] using heq)
    have hC : Continuous (fun q : (E →L[ℝ] E) × (ℂ →L[ℝ] E) ↦ q.1 (q.2 1)) :=
      continuous_fst.clm_apply ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.comp
        continuous_snd)
    have heq := tendsto_nhds_unique_of_eventuallyEq
      (((ContinuousLinearMap.apply ℝ E Complex.I).continuous.tendsto _).comp hd)
      ((hC.tendsto _).comp (hcoeff.prodMk_nhds hd)) (by
        filter_upwards [hceq] with n hn
        simpa only [Function.comp_def, w, g, χ, ContinuousLinearMap.apply_apply] using hn)
    have hread := StableExtraction.fderivWithin_read_extChart uniqueDiffWithinAt_univ
      (hv.mdifferentiable (by simp) z).mdifferentiableWithinAt hp
    simp only [fderivWithin_univ, mfderivWithin_univ] at hread
    change fderiv ℝ (χ ∘ v) z Complex.I = J.inChart p (χ (v z))
      (fderiv ℝ (χ ∘ v) z 1) at heq
    rw [hread Complex.I, hread 1, mfderiv_extChartAt_self, J.inChart_extChartAt_self] at heq
    exact heq
  have hJ : form.Tames J := by
    rw [SmoothTwoForm.tames_iff]
    intro x a ha
    change 0 < form.eval₂ x a (J.toEndomorphism x a)
    dsimp only [J]
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact D.tame _ x a ha
  have harea := lintegral_native_plane_limit_le (fun n ↦ u (σ n)) hH
    (fun n ↦ hε (σ n))
    (fun z ↦ (hσ.tendsto_atTop.eventually (hwindow (‖z‖ + 1))).mono fun n hn ↦
      hn (mem_closedBall_zero_iff.2 (le_add_of_nonneg_right zero_le_one)))
    hvval hC1 (fun n ↦ hA (σ n))
  have hnn (z : ℂ) : 0 ≤ boundaryAreaDensity form v univ z := by
    rw [boundaryAreaDensity, mfderivWithin_univ, hcr]
    by_cases ha : mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ) = 0
    · simp [ha]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ ha).le
  have hcarea : Continuous (boundaryAreaDensity form v univ) := continuousOn_univ.1
    (StableExtraction.continuousOn_boundaryAreaDensity form uniqueDiffOn_univ hv.contMDiffOn)
  have hint : Integrable (boundaryAreaDensity form v univ) :=
    (lintegral_ofReal_ne_top_iff_integrable hcarea.aestronglyMeasurable
      (Eventually.of_forall hnn)).1 ((lt_of_le_of_lt harea ENNReal.ofReal_lt_top).ne)
  have hsmooth : ContMDiff 𝓘(ℝ, ℂ) Iₘ ∞ v := contMDiffOn_univ.1
    (Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation J isOpen_univ hv.contMDiffOn
      (fun z _ ↦ hcr z))
  obtain ⟨s, hs, heq, -⟩ := StableExtraction.exists_holomorphicSphere_of_finite_area_plane
    hω hJ (hsmooth.of_le (by norm_num)) hcr hint
  refine ⟨s, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨(x : OnePoint ℂ), (y : OnePoint ℂ), by simpa only [hs] using hxy⟩
  · rw [heq]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top harea
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn),
      ENNReal.toReal_ofReal ((u 0).energy_nonneg.trans (hA 0))] at h
    exact h

end JainFirst.StripCompactness
