module

public import JainFirst.HamiltonianFirstBubbleData
public import JainFirst.StripBubbleSphereWitness
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.StripBubble4Plane
import all JainFirst.StripBubble2Separation
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripCompactnessRescaling

/-!
# A retained physical sphere in the actual infinite-distance Hofer branch

The normalized extraction is performed on the actual Hamiltonian-straightened
strips. The actual frozen time map returns the sphere to the original equation;
its varying time maps return every physical jet on the same final subsequence.
The original strip density pays for all compact and full-area footprints.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Actual infinite-boundary-distance Hofer scales construct a physical first
sphere, including every original chart jet and the original source energy
footprints. No limit map or physical convergence is supplied as a premise. -/
theorem exists_physicalFirstBubble_of_infinite_boundary_distances
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) (upper : Bool)
    (u : ℕ → Strip P input output)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hz₀ : z₀.im = if upper then 1 else 0)
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap)
        complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap)
          complexStrip y‖ ≤ 2)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    Nonempty (PhysicalFirstBubbleWitness u e upper z₀ A) := by
  let b : ℝ := if upper then 1 else 0
  let u₀ (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  have hA₀ (n : ℕ) : (u₀ n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n)
  have hex := exists_sphere_witness_of_native_infinite_boundary_distances
    hω he he' u₀ (fun _ _ ↦ rfl) hc hb ht hε hε₀ hR hscale hA₀
  obtain ⟨sraw, σ, v₀, hσ, hs₀nc, hs₀A, hv₀, _, hrel₀, _, _, hi₀, harea₀,
      hval₀, _, _, _, hjets₀, hmass₀, hshrink, hfull, _⟩ := hex
  let s₀ : HolomorphicSphere
      ((chordFlowStraightenedData P hω).complexStructure.freezeSmooth b) :=
    ⟨sraw.val, by simpa only [b, hz₀] using sraw.property⟩
  let s := chordFlowBubbleSphere P hω b s₀
  let q : PhysicalFirstBubbleComponent (if upper then L₁ else L₀)
      (P.complexStructure.freezeSmooth b) := .inl s
  let φ := chordFlowDiffeomorph P hω 0 b
  let v : ℂ → M := chordFlow P 0 b ∘ v₀
  have hsarea : s.area form = s₀.area form := chordFlowBubbleSphere_area P hω b s₀
  have hsrawArea : s₀.area form = sraw.area form := rfl
  have hsnc : ∃ x y, s.val x ≠ s.val y :=
    (chordFlowBubbleSphere_nonconstant_iff P hω b s₀).2 hs₀nc
  have hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v :=
    (chordFlowDiffeomorph P hω 0 b).contMDiff.comp hv₀
  have hdensity (z : ℂ) : boundaryAreaDensity form v univ z =
      boundaryAreaDensity form v₀ univ z := by
    change boundaryAreaDensity form (φ ∘ v₀) univ z = _
    rw [boundaryAreaDensity_comp_diffeomorph φ form uniqueDiffOn_univ
      hv₀.contMDiffOn (mem_univ z), chordFlowDiffeomorph_mpullback]
  have hi : Integrable (boundaryAreaDensity form v univ) :=
    hi₀.congr (Eventually.of_forall fun z ↦ (hdensity z).symm)
  have harea : s.area form = ∫ z : ℂ, boundaryAreaDensity form v univ z := by
    rw [hsarea, hsrawArea, harea₀]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (hdensity z).symm)
  let g (n : ℕ) := StableExtraction.planeRescale (c (σ n)) (ε (σ n))
  let w (n : ℕ) := (u₀ (σ n)).complexMap ∘ g n
  have hwindow (x : ℂ) : ∀ᶠ n in atTop,
      MapsTo (g n) (univ ∩ ball x 1) complexStrip := by
    filter_upwards [hσ.tendsto_atTop.eventually
      (eventually_mapsTo_open_strip_of_distances hε hb ht (‖x‖ + 2))] with n hn z hz
    apply Ioo_subset_Icc_self (hn ?_)
    rw [mem_closedBall_zero_iff]
    have ht := norm_add_le x (z - x)
    rw [show x + (z - x) = z by abel] at ht
    have hzdist := mem_ball.1 hz.2
    rw [dist_eq_norm] at hzdist
    linarith
  have hsm (x : ℂ) (_hx : x ∈ (univ : Set ℂ)) :
      ∃ r > 0, ∀ᶠ n in atTop,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (w n) (univ ∩ ball x r) :=
    ⟨1, zero_lt_one, (hwindow x).mono fun n hn ↦
      (u₀ (σ n)).complexMap_smooth.comp
        (StableExtraction.contDiff_planeRescale (c (σ n)) (ε (σ n))).contMDiff.contMDiffOn hn⟩
  have hval (x : ℂ) (_hx : x ∈ (univ : Set ℂ)) :
      Tendsto (fun p : ℕ × ℂ ↦ w p.1 p.2)
        (atTop ×ˢ 𝓝[univ] x) (𝓝 (v₀ x)) := by
    apply he.isInducing.tendsto_nhds_iff.2
    have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
      (mem_univ x) (tendstoLocallyUniformlyOn_univ.2 hval₀)
      ((he.continuous.comp hv₀.continuous).continuousWithinAt)
    simpa only [w, g, Function.comp_def] using h
  have hbd (p : M) (x : ℂ) (hx : x ∈ (univ : Set ℂ))
      (hpx : v₀ x ∈ (extChartAt I p).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
        ∀ z ∈ univ ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n) univ z‖ ≤ B :=
    exists_local_chart_jets_of_convergence_on isClosed_univ uniqueDiffOn_univ hx
      hv₀.contMDiffOn hpx (fun k ↦ by
        simpa only [iteratedFDerivWithin_univ, univ_inter] using hjets₀ p k)
  let Ftime (p : ℝ × M) : M := chordFlow P 0 p.1 p.2
  have hFtime : ContMDiff ((𝓘(ℝ)).prod I) I ∞ Ftime :=
    (chordFlow_contMDiff P hω.isNondegenerate).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have htime : Tendsto (fun n ↦ (c (σ n)).im) atTop (𝓝 b) := by
    simpa only [b, hz₀, Function.comp_def] using
      (continuous_im.tendsto z₀).comp (hc.comp hσ.tendsto_atTop)
  have him (n : ℕ) (z : ℂ) : (g n z).im = (c (σ n)).im + ε (σ n) * z.im := by
    simp [g, StableExtraction.planeRescale, real_smul]
  have hphysical {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      [FiniteDimensional ℝ T] (η : M → T) {V : Set M} (hV : IsOpen V)
      (hη : ContMDiffOn I 𝓘(ℝ, T) ∞ η V) :
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (η ∘ (u (σ n)).complexMap ∘ g n) univ)
        (iteratedFDerivWithin ℝ k (η ∘ v) univ) atTop (univ ∩ v ⁻¹' V) := by
    have hflow := tendstoLocallyUniformlyOn_within_jets_varyingTimeMap_on
      isClosed_univ (convex_univ : Convex ℝ (univ : Set ℂ)) uniqueDiffOn_univ (by simp)
      Ftime hFtime htime (hε₀.comp hσ.tendsto_atTop) hv₀.contMDiffOn hval hsm hbd hV hη
    apply tendstoLocallyUniformlyOn_within_jets_congr_local inter_subset_left ?_ hflow
    intro x _
    refine ⟨1, zero_lt_one, (hwindow x).mono fun n hn z hz ↦ ?_⟩
    change η (chordFlow P 0 ((c (σ n)).im + ε (σ n) * z.im)
      ((u₀ (σ n)).complexMap (g n z))) = _
    rw [← him]
    exact congrArg η (chordFlowStraightenedStrip_complexMap_recover hω (u (σ n)) (hn hz))
  have hchart (n : ℕ) : q.chart upper (c (σ n)) (ε (σ n)) = g n := rfl
  refine ⟨{
    component := q
    sub := σ
    strictMono := hσ
    center := c ∘ σ
    scale := ε ∘ σ
    scale_pos := fun n ↦ hε (σ n)
    scale_tendsto_zero := hε₀.comp hσ.tendsto_atTop
    center_tendsto := hc.comp hσ.tendsto_atTop
    boundary_center := ?_
    source_inclusion := ?_
    limit := v
    smooth := hv.contMDiffOn
    relation := ?_
    nonconstant := hsnc
    area_integrable := by simpa only [q, PhysicalFirstBubbleComponent.locus, integrableOn_univ] using hi
    area_eq := by simpa only [q, PhysicalFirstBubbleComponent.locus,
      PhysicalFirstBubbleComponent.area, setIntegral_univ] using harea
    area_le := (hsarea.trans hsrawArea).le.trans hs₀A
    embedded_jets := ?_
    chart_jets := ?_
    compact_mass := ?_
    shrinking := hshrink
    full_mass := ?_ }⟩
  · intro d hd
    change Sum.inl s = Sum.inr d at hd
    cases hd
  · intro K hK _
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [hσ.tendsto_atTop.eventually
      (eventually_mapsTo_open_strip_of_distances hε hb ht r)] with n hn z hz
    exact Ioo_subset_Icc_self (hn (hr hz))
  · intro z _
    change chordFlow P 0 b (s₀.val (z : OnePoint ℂ)) = chordFlow P 0 b (v₀ z)
    exact congrArg (chordFlow P 0 b) (hrel₀ z)
  · intro k
    simpa only [hchart, q, PhysicalFirstBubbleComponent.locus, Function.comp_def,
      preimage_univ, inter_univ] using hphysical e isOpen_univ he'.contMDiff.contMDiffOn k
  · intro p k
    have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (extChartAt I p).source := by
      simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
    simpa only [hchart, q, PhysicalFirstBubbleComponent.locus, Function.comp_def] using
      hphysical (extChartAt I p) (isOpen_extChartAt_source p) hχ k
  · intro K hK _
    have htarget : (∫ z in K, boundaryAreaDensity form v₀ univ z) =
        ∫ z in K, boundaryAreaDensity form v univ z :=
      setIntegral_congr_fun hK.measurableSet (fun z _ ↦ (hdensity z).symm)
    simpa only [hchart, q, PhysicalFirstBubbleComponent.locus, g, affineFootprint,
      StableExtraction.planeRescale, Function.comp_def, u₀,
      chordFlowStraightenedStrip_complexDensity, htarget] using hmass₀ K hK
  · simpa only [hchart, q, PhysicalFirstBubbleComponent.locus,
      PhysicalFirstBubbleComponent.area, g, affineFootprint,
      StableExtraction.planeRescale, Function.comp_def, u₀,
      chordFlowStraightenedStrip_complexDensity, hsarea, hsrawArea, univ_inter] using hfull

end JainFirst.StripCompactness
