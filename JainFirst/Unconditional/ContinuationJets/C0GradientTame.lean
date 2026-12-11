module

public import JainFirst.Unconditional.ContinuationJets.C0GradientOpen
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactGraphTame
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels

/-!
# The actual triangular graph needs only local tameness

A constant base area form is chosen on each compact graph image before the
rescaling argument. Its open tame neighborhood supplies the local exclusion.
Equations and traces may hold only eventually on each fixed source window;
this is essential for translates of a continuation recovery at an escaping
end. The common derivative bound nevertheless concerns the whole sequence.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R2" => (ℝ × ℝ)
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

local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- The locally tame original graph has a uniform embedded first-derivative
bound on every compact closed-strip window. The local equations and traces
can be eventually exact, which retains the whole translated continuation
sequence at either autonomous end. -/
theorem tame_graph_compact_gradient_bound_of_locallyUniformly
    {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
    (J : SmoothAlmostComplexStructure IG (R2 × M))
    (hH : ∀ p (a : TangentSpace IG p), (J p a).1 = (-a.1.2, a.1.1))
    (hT : ∀ (p : R2 × M) (a : TangentSpace I p.2), a ≠ 0 →
      0 < form.eval₂ p.2 a (J p (0, a)).2)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ, W) ∞ e)
    {w : ℕ → ℂ → R2 × M} {v₀ : ℂ → R2 × M}
    (hw : ∀ n, ContMDiffOn IC IG ∞ (w n) complexStrip)
    (hv₀ : ContinuousOn v₀ complexStrip)
    (hval : TendstoLocallyUniformlyOn w v₀ atTop complexStrip)
    (hLocalCompact : ∀ z₀ ∈ complexStrip, ∃ K : Set (R2 × M), IsCompact K ∧
      ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    (hLocalEquation : ∀ z₀ ∈ complexStrip, ∀ᶠ n in atTop,
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1,
        mfderiv IC IG (w n) z Complex.I = J (w n z) (mfderiv IC IG (w n) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 0 →
        w n z ∈ range (Prod.map (graphBoundaryLine 0) j₀)) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 1 →
        w n z ∈ range (Prod.map (graphBoundaryLine 1) j₁))) :
    ∀ A : Set ℂ, IsCompact A → A ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ A,
      ‖fderivWithin ℝ (e ∘ w n) complexStrip z‖ ≤ C := by
  intro A hA hAS
  apply nativeC0_compact_uniform_bound_of_no_diverging_diagonal
    (fun n z ↦ ‖fderivWithin ℝ (e ∘ w n) complexStrip z‖) A hA
  · intro n
    have hs : ContDiffOn ℝ ∞ (e ∘ w n) complexStrip :=
      contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (hw n))
    exact ((hs.continuousOn_fderivWithin Extraction.uniqueDiffOn_complexStrip (by simp)).norm).mono hAS
  · intro σ z z₀ hσ hz hlim hblow
    have hz₀ : z₀ ∈ complexStrip :=
      isClosed_complexStrip.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hAS (hz n))
    obtain ⟨K, hK, hConf⟩ := hLocalCompact z₀ hz₀
    have hvK : MapsTo v₀ (complexStrip ∩ ball z₀ 1) K := by
      intro q hq
      exact hK.isClosed.mem_of_tendsto (hval.tendsto_at hq.1)
        (Eventually.of_forall fun n ↦ hConf n hq)
    obtain ⟨Cb, hCb, U, hKU, hTame⟩ :=
      exists_tame_open_neighborhood_of_confined_graph form J hH hT hK
    let Ω := (graphPlaneForm Cb hCb.ne').prod form
    have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate Cb hCb.ne').prod hf
    have hJU : SmoothTwoForm.Tames
        (SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω : SmoothTwoForm IG U)
        (restrictGraphStructure J U) :=
      restrictGraphStructure_tame U (fun p hp a ha ↦ hTame p hp a ha)
    let base : U := ⟨v₀ z₀, hKU (hvK ⟨hz₀, mem_ball_self one_pos⟩)⟩
    have hG₀ := graphProductLabel_isLagrangian Cb hCb.ne' 0 hf hj₀
    have hG₁ := graphProductLabel_isLagrangian Cb hCb.ne' 1 hf hj₁
    have hE := hσ.eventually (hLocalEquation z₀ hz₀)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hE
    let τ (n : ℕ) := n + N
    have hτ : Tendsto τ atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_add_right n N) tendsto_id
    have htail (n : ℕ) : N ≤ τ n := Nat.le_add_left N n
    let w' (n : ℕ) := w (σ (τ n))
    have hw' (n : ℕ) : ContMDiffOn IC IG ∞ (w' n) complexStrip := hw _
    have hlim' := hlim.comp hτ
    have hblow' := hblow.comp hτ
    have hs (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ w' n) complexStrip :=
      contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (hw' n))
    obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, hShrink, hScale⟩ :=
      exists_normalized_strip_scales
        (fun n ↦ ((hs n).continuousOn_fderivWithin Extraction.uniqueDiffOn_complexStrip (by simp)).norm)
        (fun _ _ _ ↦ norm_nonneg _) (fun n ↦ hAS (hz (τ n))) hz₀ hlim' hblow'
    exact not_normalized_open_graph_of_locallyUniformly hΩ J U base hJU
      hG₀ hG₁ (graphProductLabel_closed 0 hc₀) (graphProductLabel_closed 1 hc₁)
      he he' (fun n ↦ (hw' n).mono inter_subset_left)
      (fun n ↦ (hN (τ n) (htail n)).1)
      (fun n ↦ (hN (τ n) (htail n)).2.1)
      (fun n ↦ (hN (τ n) (htail n)).2.2)
      hK hKU (fun n ↦ hConf (σ (τ n))) (fun _ hq ↦ hKU (hvK hq))
      (hv₀.mono inter_subset_left)
      ((hval.comp_tendsto (hσ.comp hτ)).mono inter_subset_left)
      hcS hc hε hε₀ hR hShrink hScale

end JainFirst.Unconditional.ContinuationJets
