module

public import JainFirst.Unconditional.ContinuationJets.C0GradientNormalized
public import JainFirst.Floer.NativeStripC0GradientCompact
public import JainFirst.Unconditional.Extraction.LevelChartConvergence

/-!
# First-derivative bounds from the original graph values

The Hofer scale is selected from the actual embedded derivative. The three
strip rescaling geometries are then excluded by the value-convergence theorem.
Compactness of the source window upgrades exclusion on every divergent diagonal
to one bound for the complete original sequence, including its finite prefix.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "IC" => 𝓘(ℝ, ℂ)

variable {E H M W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}
  {j₀ : N₀ → M} {j₁ : N₁ → M}

/-- The actual normalized graph has neither a plane nor either signed
half-plane rescaling when the original maps converge locally uniformly. -/
theorem not_normalized_graph_of_locallyUniformly
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
    {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
    (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
    (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
      mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
    (hTrace₀ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 0 → w n z ∈ range j₀)
    (hTrace₁ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 1 → w n z ∈ range j₁)
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
    (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
  have hz₀ : z₀ ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hc (Eventually.of_forall hcS)
  obtain ⟨σ, hσ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · exact not_normalized_plane_of_locallyUniformly he he' J hz₀
      (fun n ↦ hw (σ n)) (fun n ↦ hCR (σ n)) hK (fun n ↦ hConf (σ n)) hv₀
      (hval.comp_tendsto hσ.tendsto_atTop) (hc.comp hσ.tendsto_atTop) hp.1 hp.2
      (fun n ↦ hε (σ n)) (hε₀.comp hσ.tendsto_atTop) (hR.comp hσ.tendsto_atTop)
      (hShrink.comp hσ.tendsto_atTop) (hσ.tendsto_atTop.eventually hScale)
  · obtain ⟨b, hb, hGap, -⟩ := hl
    exact not_normalized_halfPlane_of_locallyUniformly he he' hj₀ hc₀ J hTame false
      (fun n ↦ hw (σ n)) (fun n ↦ hCR (σ n)) (fun n ↦ hTrace₀ (σ n))
      hK (fun n ↦ hConf (σ n)) hv₀ (hval.comp_tendsto hσ.tendsto_atTop)
      (fun n ↦ hcS (σ n)) (hc.comp hσ.tendsto_atTop) (fun n ↦ hε (σ n))
      (hε₀.comp hσ.tendsto_atTop) (hR.comp hσ.tendsto_atTop)
      (hShrink.comp hσ.tendsto_atTop) hb hGap (hσ.tendsto_atTop.eventually hScale)
  · obtain ⟨b, hb, hGap, -⟩ := ht
    exact not_normalized_halfPlane_of_locallyUniformly he he' hj₁ hc₁ J hTame true
      (fun n ↦ hw (σ n)) (fun n ↦ hCR (σ n)) (fun n ↦ hTrace₁ (σ n))
      hK (fun n ↦ hConf (σ n)) hv₀ (hval.comp_tendsto hσ.tendsto_atTop)
      (fun n ↦ hcS (σ n)) (hc.comp hσ.tendsto_atTop) (fun n ↦ hε (σ n))
      (hε₀.comp hσ.tendsto_atTop) (hR.comp hσ.tendsto_atTop)
      (hShrink.comp hσ.tendsto_atTop) hb hGap (hσ.tendsto_atTop.eventually hScale)

/-- A fixed tame graph equation with its actual Lagrangian labels admits no
derivative blow-up along a convergent-source diagonal of a C0 convergent
sequence. Local compact image control is enough. -/
theorem no_graph_gradient_blowup_of_locallyUniformly
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
    {w : ℕ → ℂ → M} {v₀ : ℂ → M}
    (hw : ∀ n, ContMDiffOn IC I ∞ (w n) complexStrip)
    (hCR : ∀ n z, z.im ∈ Ioo (0 : ℝ) 1 →
      mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
    (hTrace₀ : ∀ n z, z ∈ complexStrip → z.im = 0 → w n z ∈ range j₀)
    (hTrace₁ : ∀ n z, z ∈ complexStrip → z.im = 1 → w n z ∈ range j₁)
    (hv₀ : ContinuousOn v₀ complexStrip)
    (hval : TendstoLocallyUniformlyOn w v₀ atTop complexStrip)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hlim : Tendsto z atTop (𝓝 z₀))
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (e ∘ w n) complexStrip (z n)‖) atTop atTop) : False := by
  have hz₀ : z₀ ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hlim (Eventually.of_forall hz)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ w n) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (hw n))
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, hShrink, hScale⟩ :=
    exists_normalized_strip_scales
      (fun n ↦ ((hf n).continuousOn_fderivWithin Extraction.uniqueDiffOn_complexStrip (by simp)).norm)
      (fun _ _ _ ↦ norm_nonneg _) hz hz₀ hlim hblow
  exact not_normalized_graph_of_locallyUniformly he he' hj₀ hj₁ hc₀ hc₁ J hTame
    (fun n ↦ (hw n).mono inter_subset_left) (fun n z hz ↦ hCR n z hz.1)
    (fun n z hz ↦ hTrace₀ n z hz.1) (fun n z hz ↦ hTrace₁ n z hz.1)
    hK hConf (hv₀.mono inter_subset_left) (hval.mono inter_subset_left)
    hcS hc hε hε₀ hR hShrink hScale

/-- Every compact source set has a common original embedded first-derivative
bound. Finite initial segments are included by source compactness, not by an
extra analytic estimate or a change to the convergent sequence. -/
theorem graph_compact_gradient_bound_of_locallyUniformly
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
    {w : ℕ → ℂ → M} {v₀ : ℂ → M}
    (hw : ∀ n, ContMDiffOn IC I ∞ (w n) complexStrip)
    (hCR : ∀ n z, z.im ∈ Ioo (0 : ℝ) 1 →
      mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
    (hTrace₀ : ∀ n z, z ∈ complexStrip → z.im = 0 → w n z ∈ range j₀)
    (hTrace₁ : ∀ n z, z ∈ complexStrip → z.im = 1 → w n z ∈ range j₁)
    (hv₀ : ContinuousOn v₀ complexStrip)
    (hval : TendstoLocallyUniformlyOn w v₀ atTop complexStrip)
    (hLocalCompact : ∀ z₀ ∈ complexStrip, ∃ K : Set M, IsCompact K ∧
      ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K) :
    ∀ A : Set ℂ, IsCompact A → A ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ A,
      ‖fderivWithin ℝ (e ∘ w n) complexStrip z‖ ≤ C := by
  intro A hA hAS
  apply nativeC0_compact_uniform_bound_of_no_diverging_diagonal
    (fun n z ↦ ‖fderivWithin ℝ (e ∘ w n) complexStrip z‖) A hA
  · intro n
    have hf : ContDiffOn ℝ ∞ (e ∘ w n) complexStrip :=
      contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (hw n))
    exact ((hf.continuousOn_fderivWithin Extraction.uniqueDiffOn_complexStrip (by simp)).norm).mono hAS
  · intro σ z z₀ hσ hz hlim hblow
    have hz₀ : z₀ ∈ complexStrip :=
      isClosed_complexStrip.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hAS (hz n))
    obtain ⟨K, hK, hConf⟩ := hLocalCompact z₀ hz₀
    exact no_graph_gradient_blowup_of_locallyUniformly he he' hj₀ hj₁ hc₀ hc₁ J hTame
      (fun n ↦ hw (σ n)) (fun n ↦ hCR (σ n))
      (fun n ↦ hTrace₀ (σ n)) (fun n ↦ hTrace₁ (σ n)) hv₀
      (hval.comp_tendsto hσ) (fun n ↦ hAS (hz n)) hlim hK (fun n ↦ hConf (σ n)) hblow

end JainFirst.Unconditional.ContinuationJets
