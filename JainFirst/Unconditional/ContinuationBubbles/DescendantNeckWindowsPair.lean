module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckWindowsCharge

/-! The declared attachment used by affine packing is not an abstract
pair label. An annular seed charges the actual ancestor window, so if
its complement has the fixed threshold bound, the new pair is a
literal finite attachment or truly distant. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- For robustly localized native mass, a newly normalized annular chart
fits the true finite-attaching-coordinate/distant dichotomy of the
ancestor's packing. If the finite point exists, its placement in the
recorded exceptional set follows from the original mass lower bound,
not from an unverified incidence assignment. -/
theorem native_neck_child_ancestor_packing_case
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {a b x c : ℕ → ℂ} {r ε ρ : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (hε : ∀ n, ε n ≠ 0) (hd : ∀ n, 0 < dist (x n) (b n)) {p : ℂ}
    (hAncestor : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hc : Tendsto (fun n ↦ dist (c n) (x n) / dist (x n) (b n)) atTop (𝓝 0))
    (hNew : Tendsto (fun n ↦ |ε n| / dist (x n) (b n)) atTop (𝓝 0))
    (hSeed : Tendsto (fun n ↦ ρ n / dist (x n) (b n)) atTop (𝓝 0)) {η : ℝ}
    (hMass : ∀ n, η ≤ ∫ z in ball (x n) (ρ n), continuationBubbleComplexDensity (u (σ n)) z)
    {Z : Finset ℂ}
    (hExclude : ∀ w ∉ Z, ∃ s > 0, ∀ᶠ n in atTop, (∫ z in ball w s,
      affineDensityPullback (a n) (r n) (continuationBubbleComplexDensity (u (σ n))) z) < η) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      ((∃ q ∈ Z, Tendsto (fun n ↦ (c (τ n)-a (τ n))/(r (τ n) : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ ε (τ n)/r (τ n)) atTop (𝓝 0) ∧
        ∀ s > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball q s,
          affineDensityPullback (a (τ n)) (r (τ n))
            (continuationBubbleComplexDensity (u (σ (τ n)))) z)
      ∨ Tendsto (fun n ↦ dist (c (τ n)) (a (τ n)) / max |r (τ n)| |ε (τ n)|) atTop atTop) := by
  obtain ⟨τ,hτ,hFin | hFar⟩ := neck_child_ancestor_incidence_refinement hr hε hd hAncestor hc hNew
  · obtain ⟨q,hD,hx,hc',hε'⟩ := hFin
    have hρ : Tendsto (fun n ↦ ρ (τ n) / |r (τ n)|) atTop (𝓝 0) := by
      have h := (hSeed.comp hτ.tendsto_atTop).mul hD
      rw [zero_mul] at h
      refine h.congr fun n ↦ ?_
      change (ρ (τ n) / dist (x (τ n)) (b (τ n))) *
        (dist (x (τ n)) (b (τ n)) / |r (τ n)|) = _
      field_simp [(hd (τ n)).ne',abs_ne_zero.2 (hr (τ n))]
    have hq := native_neck_finite_ancestor_mem_declared_concentrations u (σ ∘ τ)
      (fun n ↦ hr (τ n)) hx hρ (fun n ↦ hMass (τ n)) (Z := Z) (fun w hw ↦ by
        obtain ⟨s,hs,hS⟩ := hExclude w hw
        exact ⟨s,hs,hτ.tendsto_atTop.eventually hS⟩)
    exact ⟨τ,hτ,hσ.comp hτ,Or.inl ⟨q,hq,hc',hε',
      native_neck_finite_ancestor_is_concentration u (σ ∘ τ)
        (fun n ↦ hr (τ n)) hx hρ (fun n ↦ hMass (τ n))⟩⟩
  · exact ⟨τ,hτ,hσ.comp hτ,Or.inr hFar⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_neck_child_ancestor_packing_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_neck_child_ancestor_packing_case
