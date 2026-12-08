module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNormalizedSphere
public import JainFirst.Unconditional.ContinuationBubbles.RescalingNormalization
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryFixedGeometry
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! Actual persistent native mass at a strict interior point, not an
assumed normalization or limiting plane, produces a genuine sphere. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- Persistent positive original mass at a genuine interior point produces
one nonconstant positive-area sphere for the original frozen datum. The
subsequence, centres, scales and all limiting graph jets are returned in
the literal source graph of the original continuation strips. -/
theorem exists_native_sphere_at_interior_concentration
    (hω : form.IsSymplectic) {i : M → Y} (hi : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ i)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {K : Set M} (hK : IsCompact K) (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {z₀ : ℂ} (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hMass : ∀ r > 0, ∀ᶠ n in atTop, δ ≤
      ∫ z in ball (L z₀) r ∩ openStrip, continuationDensity D (u n).map z)
    {Q : Set R2} (hQ : MeasurableSet Q) (hNear : Q ∈ 𝓝 (L z₀))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ q in Q ∩ openStrip, continuationDensity D (u n).map q) ≤ A) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → ℂ) (ε : ℕ → ℝ) (Γ : ℂ → R2 × M)
      (s : HolomorphicSphere (D.complexStructure.freezeSmooth (L z₀))),
      StrictMono σ ∧ (∀ n, c n ∈ complexStrip) ∧ Tendsto c atTop (𝓝 z₀) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ContMDiff IC IG ∞ Γ ∧ (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area form ∧ s.area form ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (Γ z).2) ∧
      Tendsto (Prod.snd ∘ Γ) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ x, s.val x ∈ K) ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt IG p ∘ continuationPhysicalComplexGraph (u (σ n)) ∘
          StableExtraction.planeRescale (c n) (ε n)))
        (iteratedFDeriv ℝ k (extChartAt IG p ∘ Γ)) atTop (Γ ⁻¹' (extChartAt IG p).source) := by
  let e := Prod.map (id : R2 → R2) i
  have he : IsSmoothEmbedding IG 𝓘(ℝ,R2 × Y) ∞ e := fixed_physical_graph_smoothEmbedding hi
  let g (n : ℕ) := e ∘ continuationPhysicalComplexGraph (u n)
  let K₁ := closedBall (L z₀) 1 ×ˢ (i '' K)
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).prod (hK.image hi.isEmbedding.continuous)
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g n) complexStrip := contMDiffOn_iff_contDiffOn.1
    (he.isImmersion.contMDiff.comp_contMDiffOn (continuationPhysicalComplexGraph_smooth (u n)))
  have hgK (n : ℕ) : MapsTo (g n) (complexStrip ∩ L ⁻¹' ball (L z₀) 1) K₁ := by
    intro z hz
    exact ⟨ball_subset_closedBall hz.2,mem_image_of_mem _ (hConf n (show L z ∈ closedStrip from hz.1))⟩
  obtain ⟨σ,c,ε,R,hσ,hcS,hε,hc,hε₀,hR,hShrink,hScale⟩ :=
    exists_normalized_continuation_graph_scales hω.2 hi.isEmbedding hi.isImmersion u hK hConf hg
      (contDiff_snd : ContDiff ℝ 1 (Prod.snd : R2 × Y → Y))
      (fun n z _ ↦ rfl) hK₁ hgK hδ hMass
  obtain ⟨τ,hτ,hd | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · let u' := u ∘ σ ∘ τ
    let c' := c ∘ τ
    let ε' := ε ∘ τ
    let R' := R ∘ τ
    have hScale' : ∀ᶠ n in atTop,
        ε' n * ‖fderivWithin ℝ (e ∘ (Diffeomorph.refl IG (R2 × M) ∞).symm ∘
          continuationPhysicalComplexGraph (u' n)) complexStrip (c' n)‖ = 1 ∧
          ∀ z ∈ complexStrip, dist (c' n) z ≤ ε' n * R' n →
            ε' n * ‖fderivWithin ℝ (e ∘ (Diffeomorph.refl IG (R2 × M) ∞).symm ∘
              continuationPhysicalComplexGraph (u' n)) complexStrip z‖ ≤ 2 :=
      hτ.tendsto_atTop.eventually hScale
    obtain ⟨ρ,Γ,s,hρ,hΓ,_,hNC,hPos,hBound,hEq,hLim,hAll,_,hJets⟩ :=
      exists_native_interior_sphere_of_normalized hω (Diffeomorph.refl IG (R2 × M) ∞)
        hi.isEmbedding hi.isImmersion.contMDiff he.isEmbedding he.isImmersion u' hK
        (fun n ↦ hConf (σ (τ n))) (hc.comp hτ.tendsto_atTop) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) hd.1 hd.2 (hR.comp hτ.tendsto_atTop)
        (hShrink.comp hτ.tendsto_atTop) hScale' hQ hNear
        ((hσ.comp hτ).tendsto_atTop.eventually hA)
    exact ⟨σ ∘ τ ∘ ρ,c' ∘ ρ,ε' ∘ ρ,Γ,s,hσ.comp (hτ.comp hρ),
      fun n ↦ hcS (τ (ρ n)),hc.comp (hτ.comp hρ).tendsto_atTop,fun n ↦ hε (τ (ρ n)),
      hε₀.comp (hτ.comp hρ).tendsto_atTop,hΓ,hNC,hPos,hBound,hEq,hLim,hAll,hJets⟩
  · obtain ⟨b,_,hLower,_⟩ := hl
    have hZero := im_eq_zero_of_finite_lower_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hLower
    exact (hz₀.1.ne' hZero).elim
  · obtain ⟨t,_,hUpper,_⟩ := ht
    have hOne := im_eq_one_of_finite_upper_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hUpper
    exact (hz₀.2.ne hOne).elim

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_sphere_at_interior_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_sphere_at_interior_concentration
