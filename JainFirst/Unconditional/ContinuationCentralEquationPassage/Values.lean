module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
public import JainFirst.Unconditional.ContinuationEndWindowPassage.CompactValues

/-! Compact value convergence on the original punctured closed strip,
preserving the actual boundary labels at each source point. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Extraction.SmallEnergy ContinuationEndWindowPassage

set_option autoImplicit false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

theorem continuation_limit_original_traces {u : ℕ → ContinuationStrip D lower upper input output}
    {v : R2 → M} {S : Set R2} (hClosed₀ : ∀ s, IsClosed (lower s))
    (hClosed₁ : ∀ s, IsClosed (upper s))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop S) :
    (∀ z ∈ S, z.2 = 0 → v z ∈ lower (stripParameter z.1)) ∧
    (∀ z ∈ S, z.2 = 1 → v z ∈ upper (stripParameter z.1)) := by
  constructor
  · intro z hz hz0
    apply (hClosed₀ _).mem_of_tendsto (hconv.tendsto_at hz)
    exact Eventually.of_forall fun n ↦ by
      simpa [stripMap, hz0, chordParameter] using (u n).atLower (stripParameter z.1)
  · intro z hz hz1
    apply (hClosed₁ _).mem_of_tendsto (hconv.tendsto_at hz)
    exact Eventually.of_forall fun n ↦ by
      simpa [stripMap, hz1, chordParameter] using (u n).atUpper (stripParameter z.1)

/-- The fixed nonautonomous continuation problem has a compact-value subsequence
off the prescribed concentration set. Translation of a member or a separate
choice of subsequence for its moving trace is not required. -/
theorem continuation_central_compact_values {i : M → Y} (hi : Isometry i)
    (hiSmooth : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {K : Set M} (hK : IsCompact K) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, continuationDensity D (u n).map q))
    (Z : Finset R2)
    (hEn : ∀ z ∈ closedStrip \ (Z : Set R2), ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in W z r, continuationDensity D (u n).map q) < δ / 2) :
    ∃ (σ : ℕ → ℕ) (v : R2 → M), StrictMono σ ∧
      ContinuousOn v (closedStrip \ (Z : Set R2)) ∧
      MapsTo v (closedStrip \ (Z : Set R2)) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (σ n)).map)
        v atTop (closedStrip \ (Z : Set R2)) := by
  classical
  let f : ℕ → R2 → M := fun n ↦ stripMap (u n).map
  let S : Set R2 := closedStrip \ (Z : Set R2)
  have hc : ∀ n, ContinuousOn (i ∘ f n) closedStrip := fun n ↦
    hi.continuous.comp_continuousOn (u n).smooth.continuousOn
  have hcK : ∀ n, MapsTo (i ∘ f n) closedStrip (i '' K) := fun n z hz ↦
    ⟨f n z, hConf n hz, rfl⟩
  have hLip : ∀ z ∈ S, ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∀ᶠ n in atTop,
      LipschitzOnWith L (i ∘ f n) (S ∩ ball z r) := by
    intro z hz
    obtain ⟨r, hr, hR⟩ := hEn z hz
    obtain ⟨B, hB, hDer⟩ := continuation_gradient_bound_on_subwindow hδ hC u hEstimate hr hR
    refine ⟨r / 2, half_pos hr, ⟨B, hB⟩, ?_⟩
    filter_upwards [hDer] with n hn
    have hs : DifferentiableOn ℝ (i ∘ f n) closedStrip := by
      exact (contMDiffOn_iff_contDiffOn.1
        (hiSmooth.comp_contMDiffOn ((u n).smooth.of_le (by simp)))).differentiableOn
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
  exact ⟨σ, v, hσ, hVconv.continuousOn
    (Eventually.of_forall fun n ↦ (u (σ n)).smooth.continuousOn.mono sdiff_subset).frequently,
    hvK, hVconv⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_central_compact_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_central_compact_values

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_limit_original_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_limit_original_traces
