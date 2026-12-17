module

public import JainFirst.StripBubbleLocalMass
public import JainFirst.StripBubble3Footprints
public import JainFirst.HamiltonianBoundaryFlowJets
public import JainFirst.StripBubbleChartJetBounds
public import JainFirst.StableExtraction3PlaneArea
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
# Retained native sphere witnesses on one physical subsequence

Normalized infinite-boundary-distance rescalings construct a smooth entire
plane, its smooth sphere compactification, every embedded and chart jet, and
compact physical area limits. The final footprint diagonal retains those same
maps and jets while its expanding windows capture the whole sphere area.
No limiting map, convergence or area identity is supplied as a premise.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  [Iₘ.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold Iₘ ∞ M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- The normalized full-plane branch retains its entire geometric witness, including
its actual affine reparametrizations and full-area shrinking physical footprints. -/
theorem exists_sphere_witness_of_native_infinite_boundary_distances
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
    ∃ (s : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth z₀.im))
      (σ : ℕ → ℕ) (v : ℂ → M),
      StrictMono σ ∧ (∃ x y, s.val x ≠ s.val y) ∧ s.area form ≤ A ∧
      ContMDiff 𝓘(ℝ, ℂ) Iₘ ∞ v ∧
      (∀ z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z Complex.I =
        (D.complexStructure.freezeSmooth z₀.im) (v z) (mfderiv 𝓘(ℝ, ℂ) Iₘ v z (1 : ℂ))) ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = v z) ∧
      Tendsto v (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      ‖fderiv ℝ (e ∘ v) 0‖ = 1 ∧
      Integrable (boundaryAreaDensity form v univ) ∧
      s.area form = ∫ z : ℂ, boundaryAreaDensity form v univ z ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ (u (σ n)).complexMap ∘
        StableExtraction.planeRescale (c (σ n)) (ε (σ n))) (e ∘ v) atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (e ∘ (u (σ n)).complexMap ∘
        StableExtraction.planeRescale (c (σ n)) (ε (σ n)))) (fderiv ℝ (e ∘ v)) atTop ∧
      (∀ z a, Tendsto (fun n ↦
        (⟨(u (σ n)).complexMap (c (σ n) + ε (σ n) • z),
          mfderiv 𝓘(ℝ, ℂ) Iₘ ((u (σ n)).complexMap ∘
            StableExtraction.planeRescale (c (σ n)) (ε (σ n))) z a⟩ : TangentBundle Iₘ M))
        atTop (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℂ) Iₘ v z a⟩)) ∧
      (∀ k : ℕ, TendstoLocallyUniformly (fun n ↦ iteratedFDeriv ℝ k
        (e ∘ (u (σ n)).complexMap ∘ StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
        (iteratedFDeriv ℝ k (e ∘ v)) atTop) ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ (u (σ n)).complexMap ∘
          StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
        (iteratedFDeriv ℝ k (extChartAt Iₘ p ∘ v)) atTop
        (v ⁻¹' (extChartAt Iₘ p).source)) ∧
      (∀ K : Set ℂ, IsCompact K →
        Tendsto (fun n ↦ ∫ z in affineFootprint (c (σ n)) (ε (σ n)) K,
          (u (σ n)).complexDensity z) atTop
          (𝓝 (∫ z in K, boundaryAreaDensity form v univ z))) ∧
      Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ∫ z in affineFootprint (c (σ m)) (ε (σ m))
        (closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity z)
        atTop (𝓝 (s.area form)) ∧
      ∀ m, IsCompact (affineFootprint (c (σ m)) (ε (σ m)) (closedBall 0 ((m : ℝ) + 1))) := by
  let U : Set ℂ := univ
  have hU : MeasurableSet U := MeasurableSet.univ
  have hnear : U ∈ 𝓝 z₀ := univ_mem
  have hBudget : ∀ᶠ n in atTop, ∫ z in U, (u n).complexDensity z ≤ A :=
    Eventually.of_forall fun n ↦ by
      rw [show U = univ from rfl, setIntegral_univ, (u n).integral_complexDensity]
      exact hA n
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
  have hmass (z : ℂ) : ∀ᶠ n in atTop,
      g n z ∈ U ∧ (g n z).im ∈ Ioo (0 : ℝ) 1 := by
    have hgz : Tendsto (fun n ↦ g n z) atTop (𝓝 z₀) := by
      simpa only [g, StableExtraction.planeRescale, zero_smul, add_zero] using
        hc.add (hε₀.smul_const z)
    exact (hgz.eventually hnear).and ((hwindow (‖z‖ + 1)).mono fun n hn ↦
      hn (mem_closedBall_zero_iff.2 (le_add_of_nonneg_right zero_le_one)))
  have harea := lintegral_rescaled_native_plane_le_of_local_mass (fun n ↦ u (σ n)) hH
    (fun n ↦ hε (σ n)) hU (fun z ↦ hσ.tendsto_atTop.eventually (hmass z))
    hvval hC1 (hσ.tendsto_atTop.eventually hBudget)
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
  obtain ⟨s, hs, heq, hInfinity⟩ := StableExtraction.exists_holomorphicSphere_of_finite_area_plane
    hω hJ (hsmooth.of_le (by norm_num)) hcr hint
  have hsNc : ∃ x y, s.val x ≠ s.val y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨(x : OnePoint ℂ), (y : OnePoint ℂ), by simpa only [hs] using hxy⟩
  have hsArea : s.area form ≤ A := by
    rw [heq]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top harea
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn),
      ENNReal.toReal_ofReal ((u 0).energy_nonneg.trans (hA 0))] at h
    exact h
  have hReg (r : ℝ) : ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (w (σ n)) (ball 0 r) := by
    filter_upwards [hσ.tendsto_atTop.eventually (hwindow r)] with n hn
    exact (u (σ n)).complexMap_smooth.comp
      (StableExtraction.contDiff_planeRescale (c (σ n)) (ε (σ n))).contMDiff.contMDiffOn
      (fun z hz ↦ Ioo_subset_Icc_self (hn (ball_subset_closedBall hz)))
  have hJoint (x : ℂ) (_hx : x ∈ (univ : Set ℂ)) :
      Tendsto (fun p : ℕ × ℂ ↦ w (σ p.1) p.2) (atTop ×ˢ 𝓝[univ] x) (𝓝 (v x)) := by
    apply he.isInducing.tendsto_nhds_iff.2
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
      (mem_univ x) (tendstoLocallyUniformlyOn_univ.2 hval)
      ((he.continuous.comp hsmooth.continuous).continuousWithinAt)
    simpa only [w, g, Function.comp_def] using h
  have hsm (x : ℂ) (_hx : x ∈ (univ : Set ℂ)) : ∃ r > 0, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (w (σ n)) (univ ∩ ball x r) := by
    refine ⟨1, zero_lt_one, (hReg (‖x‖ + 2)).mono fun n hn ↦ hn.mono ?_⟩
    intro z hz
    have h := norm_add_le x (z - x)
    rw [show x + (z - x) = z by abel] at h
    have hdist := mem_ball.1 hz.2
    rw [dist_eq_norm] at hdist
    rw [mem_ball_zero_iff]
    linarith
  have hbd (p : M) (x : ℂ) (hx : x ∈ (univ : Set ℂ))
      (hp : v x ∈ (extChartAt Iₘ p).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
        ∀ z ∈ univ ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ w (σ n)) univ z‖ ≤ B :=
    exists_local_chart_jets_of_convergence_on isClosed_univ uniqueDiffOn_univ hx
      hsmooth.contMDiffOn hp (fun k ↦ by
        simpa only [iteratedFDerivWithin_univ, univ_inter] using hjets p k)
  have hejets (k : ℕ) : TendstoLocallyUniformly
      (fun n ↦ iteratedFDeriv ℝ k (e ∘ w (σ n))) (iteratedFDeriv ℝ k (e ∘ v)) atTop := by
    have h := tendstoLocallyUniformlyOn_within_jets_timeMap_on
      isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ)) uniqueDiffOn_univ (by simp)
      (fun q : ℝ × M ↦ q.2) contMDiff_snd
      (show Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds) 0
      hsmooth.contMDiffOn hJoint hsm hbd isOpen_univ he'.contMDiff.contMDiffOn k
    apply tendstoLocallyUniformlyOn_univ.1
    simpa only [iteratedFDerivWithin_univ, preimage_univ, inter_univ, Function.comp_def] using h
  have hder : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (e ∘ w (σ n)))
      (fderiv ℝ (e ∘ v)) atTop :=
    tendstoLocallyUniformlyOn_univ.1
      (HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
        (tendstoLocallyUniformlyOn_univ.2 (hejets 1)))
  have hlimarea (K : Set ℂ) (hK : IsCompact K) :
      Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (w (σ n)) univ z) atTop
        (𝓝 (∫ z in K, boundaryAreaDensity form v univ z)) :=
    StableExtraction.tendsto_plane_area_of_eventual_regularity_and_embedded_C1 form he he'
      (fun r ↦ (hReg r).mono fun _ hn ↦ hn.of_le (by simp))
      (hsmooth.of_le (by simp)) hval hder hK
  have hmass (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in atTop,
      (∫ z in K, boundaryAreaDensity form (w (σ n)) univ z) =
        ∫ z in affineFootprint (c (σ n)) (ε (σ n)) K, (u (σ n)).complexDensity z := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [hσ.tendsto_atTop.eventually (hwindow r)] with n hn
    refine (setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_).trans
      (integral_affineFootprint hK.measurableSet (c (σ n)) (hε (σ n)).ne'
        (fun z ↦ (u (σ n)).complexDensity z)).symm
    have hzS := hn (hr hz)
    have hdu := (((u (σ n)).complexMap_smoothOn
      (Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}) Subset.rfl).contMDiffAt
      ((isOpen_Ioo.preimage continuous_im).mem_nhds hzS)).mdifferentiableAt (by simp)
    have he := StableExtraction.boundaryAreaDensity_comp_complex form uniqueDiffWithinAt_univ
      (mapsTo_univ (g (σ n)) univ)
      (StableExtraction.hasDerivAt_planeRescale (c (σ n)) (ε (σ n)) z).differentiableAt
      hdu.mdifferentiableWithinAt
    rw [(StableExtraction.hasDerivAt_planeRescale (c (σ n)) (ε (σ n)) z).deriv,
      norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      (u (σ n)).complexMap_areaDensity hH hzS] at he
    exact he
  have hlocalmass (m : ℕ) := (hlimarea (closedBall 0 ((m : ℝ) + 1))
    (isCompact_closedBall _ _)).congr' (hmass _ (isCompact_closedBall _ _))
  obtain ⟨τ, hτ, hr, hm, hcmp⟩ := exists_shrinking_affineFootprints_of_local_mass_limits
    (fun n ↦ u (σ n)) (c := c ∘ σ) (ε := ε ∘ σ)
    (hε₀.comp hσ.tendsto_atTop) hint hlocalmass
  refine ⟨s, σ ∘ τ, v, hσ.comp hτ, hsNc, hsArea, hsmooth, hcr, hs, hInfinity,
    hnorm, hint, heq, ?_, ?_, ?_, ?_, ?_, ?_, hr, ?_, ?_⟩
  · simpa only [w, g, Function.comp_assoc, Function.comp_def] using hval.comp_tendsto hτ.tendsto_atTop
  · simpa only [w, g, Function.comp_assoc, Function.comp_def] using hder.comp_tendsto hτ.tendsto_atTop
  · intro z a
    simpa only [w, g, Function.comp_assoc, Function.comp_def] using
      (hC1 z a).comp hτ.tendsto_atTop
  · intro k
    simpa only [w, g, Function.comp_assoc, Function.comp_def] using (hejets k).comp_tendsto hτ.tendsto_atTop
  · intro p k
    simpa only [w, g, Function.comp_assoc, Function.comp_def] using
      (hjets p k).comp_tendsto hτ.tendsto_atTop
  · intro K hK
    have h := (hlimarea K hK).congr' (hmass K hK)
    simpa only [Function.comp_def] using h.comp hτ.tendsto_atTop
  · simpa only [Function.comp_def, heq] using hm
  · simpa only [Function.comp_def] using hcmp

end JainFirst.StripCompactness
