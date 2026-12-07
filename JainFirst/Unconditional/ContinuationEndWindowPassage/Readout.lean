module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.WindowGradient
public import JainFirst.Unconditional.ContinuationEndWindowPassage.CompactValues

/-! Compact value convergence on the unchanged punctured closed strip, with
literal limit traces on the two endpoint branes. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {P : StripData form}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

/-- Continuation strips escaping into a fixed ordinary endpoint have a
compact-value subsequence with the original traces on the supplied punctured
window. The estimates use the whole given compact target set, which need
not lie in a single target chart. -/
theorem shifted_compact_values_and_traces {i : M → Y} (hi : Isometry i)
    (hiSmooth : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {L₀ L₁ K : Set M} (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    {δ C : ℝ} (hEstimate : LocalGradientEstimate P i L₀ L₁ K δ C) (hδ : 0 < δ) (hC : 0 ≤ C)
    {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
    {input output : ℕ → C(ChordInterval, M)}
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ) (A : ℕ → Set ℝ)
    (hExact : ∀ n, (D n).ExactOnStripData P (A n))
    (hL₀ : ∀ n s, s ∈ A n → lower n (stripParameter s) = L₀)
    (hL₁ : ∀ n s, s ∈ A n → upper n (stripParameter s) = L₁)
    (hConf : ∀ n, MapsTo (stripMap (compactStripShift (a n) (u n).map)) closedStrip K)
    (Z : Finset R2)
    (hEn : ∀ z ∈ closedStrip \ (Z : Set R2), ∃ r > 0, ∀ᶠ n in atTop,
      (∀ q ∈ W z r, q.1 + a n ∈ A n) ∧
      (∫ q in W z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ / 2) :
    ∃ (σ : ℕ → ℕ) (v : R2 → M), StrictMono σ ∧
      ContinuousOn v (closedStrip \ (Z : Set R2)) ∧
      MapsTo v (closedStrip \ (Z : Set R2)) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ stripMap (compactStripShift (a (σ n)) (u (σ n)).map))
        v atTop (closedStrip \ (Z : Set R2)) ∧
      (∀ z ∈ closedStrip \ (Z : Set R2), z.2 = 0 → v z ∈ L₀) ∧
      (∀ z ∈ closedStrip \ (Z : Set R2), z.2 = 1 → v z ∈ L₁) := by
  classical
  let f : ℕ → R2 → M := fun n ↦ stripMap (compactStripShift (a n) (u n).map)
  let S : Set R2 := closedStrip \ (Z : Set R2)
  have hc : ∀ n, ContinuousOn (i ∘ f n) closedStrip := fun n ↦
    hi.continuous.comp_continuousOn ((u n).compactStripShift_smooth (a n)).continuousOn
  have hcK : ∀ n, MapsTo (i ∘ f n) closedStrip (i '' K) := fun n z hz ↦
    ⟨f n z, hConf n hz, rfl⟩
  have hLip : ∀ z ∈ S, ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∀ᶠ n in atTop,
      LipschitzOnWith L (i ∘ f n) (S ∩ ball z r) := by
    intro z hz
    obtain ⟨r, hr, hR⟩ := hEn z hz
    obtain ⟨B, hB, hDer⟩ := shifted_gradient_bound_near hEstimate hδ hC u a A
      hExact hL₀ hL₁ hConf hr hR
    refine ⟨r / 2, half_pos hr, ⟨B, hB⟩, ?_⟩
    filter_upwards [hDer] with n hn
    have hs : DifferentiableOn ℝ (i ∘ f n) closedStrip := by
      exact (contMDiffOn_iff_contDiffOn.1
        (hiSmooth.comp_contMDiffOn (((u n).compactStripShift_smooth (a n)).of_le (by simp)))).differentiableOn
        one_ne_zero
    have hL : LipschitzOnWith ⟨B, hB⟩ (i ∘ f n) (W z (r / 2)) :=
      (convex_ball z (r / 2)).inter convex_closedStrip |>.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun q hq ↦ ((hs q hq.2).hasFDerivWithinAt).mono inter_subset_right)
        (fun q hq ↦ hn q hq)
    exact hL.mono (fun q hq ↦ ⟨hq.2, hq.1.1⟩)
  obtain ⟨σ, g, hσ, hg, hgK, hconv⟩ :=
    exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz (S := closedStrip)
      (isClosed_Icc.preimage continuous_snd : IsClosed closedStrip) Z
      (hK.image hi.continuous) hc hcK hLip
  have hrange (z : R2) (hz : z ∈ S) : ∃ y : M, y ∈ K ∧ i y = g z := hgK hz
  let v : R2 → M := fun z ↦ if hz : z ∈ S then (hrange z hz).choose else f 0 z
  have hvK (z : R2) (hz : z ∈ S) : v z ∈ K := by
    simpa [v, hz] using (hrange z hz).choose_spec.1
  have hv (z : R2) (hz : z ∈ S) : i (v z) = g z := by
    simpa [v, hz] using (hrange z hz).choose_spec.2
  have hVconv : TendstoLocallyUniformlyOn (fun n ↦ f (σ n)) v atTop S := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hconv ⊢
    intro ε hε z hz
    obtain ⟨b, hb, hB⟩ := hconv ε hε z hz
    refine ⟨b ∩ S, inter_mem hb self_mem_nhdsWithin, ?_⟩
    filter_upwards [hB] with n hn y hy
    rw [← hi.dist_eq, hv y hy.2]
    exact hn y hy.1
  refine ⟨σ, v, hσ, hVconv.continuousOn
    (Eventually.of_forall fun n ↦ ((u (σ n)).compactStripShift_smooth (a (σ n))).continuousOn.mono
      sdiff_subset).frequently, hvK, hVconv, ?_, ?_⟩
  · intro z hz hz0
    obtain ⟨r, hr, hR⟩ := hEn z hz
    apply hClosed₀.mem_of_tendsto (hVconv.tendsto_at hz)
    filter_upwards [hσ.tendsto_atTop.eventually hR] with n hn
    exact shifted_at_lower (u (σ n)) (hL₀ (σ n)) (a (σ n)) hz0
      (hn.1 z ⟨mem_ball_self hr, hz.1⟩)
  · intro z hz hz1
    obtain ⟨r, hr, hR⟩ := hEn z hz
    apply hClosed₁.mem_of_tendsto (hVconv.tendsto_at hz)
    filter_upwards [hσ.tendsto_atTop.eventually hR] with n hn
    exact shifted_at_upper (u (σ n)) (hL₁ (σ n)) (a (σ n)) hz1
      (hn.1 z ⟨mem_ball_self hr, hz.1⟩)

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_compact_values_and_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_compact_values_and_traces
