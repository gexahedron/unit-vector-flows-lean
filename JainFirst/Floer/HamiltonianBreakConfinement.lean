module

public import JainFirst.Floer.HamiltonianBreakPhysicalFrame
public import JainFirst.Floer.StripNeckConnectedConfinement

/-!
# Connected no-neck control of literal Hamiltonian strips

In the exact inverse Hamiltonian frame the lower support is unchanged and the
upper support is pulled back. A uniformly short moving-frame slice lies near
one of their intersections. A connected neck anchored at an actual isolated
chord stays near that chord, including an entire exterior half-strip.
-/

@[expose] public noncomputable section

open Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "CI" => ChordInterval

variable {E H M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] {form : SmoothTwoForm I M} {D : StripData form}
  {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁} {p : Filter X}

/-- Pointwise moving-frame slice-width controls imply uniform physical
confinement along any connected neck containing a convergent anchor. -/
theorem hamiltonianStrip_eventually_connectedNeck_close_of_inverse_flow_width
    (hω : form.IsNondegenerate) (hc₀ : IsCompact L₀) (hc₁ : IsClosed L₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (g : HamiltonianChord D L₀ L₁) (u : X → Strip D input output)
    (S : X → Set CI) (a : X → CI)
    (hS : ∀ᶠ n in p, IsPreconnected (S n) ∧ a n ∈ S n)
    (ha : Tendsto (fun n ↦ (u n).map (a n, chordStart)) p (𝓝 (g.val chordStart)))
    (hWidth : ∀ δ > 0, ∀ᶠ n in p, ∀ s ∈ S n, ∀ t : CI,
      dist (chordFlow D t.val 0 ((u n).map (s, t))) ((u n).map (s, chordStart)) < δ) :
    ∀ ε > 0, ∀ᶠ n in p, ∀ s ∈ S n, ∀ t : CI, dist ((u n).map (s, t)) (g.val t) < ε := by
  let v (n : X) : C(CI × CI, M) :=
    ⟨fun z ↦ chordFlow D z.2.val 0 ((u n).map z),
      (chordFlow_contMDiff D hω).continuous.comp
        (((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).prodMk
          (u n).map.continuous)⟩
  have h₀ (n : X) (s : CI) : v n (s, 0) = (u n).map (s, chordStart) := by
    change chordFlow D 0 0 ((u n).map (s, chordStart)) = (u n).map (s, chordStart)
    exact chordFlow_self D 0 _
  have h₁ (n : X) (s : CI) : v n (s, 1) ∈ chordFlow D 0 1 ⁻¹' L₁ := by
    change chordFlow D 0 1 (chordFlow D 1 0 ((u n).map (s, chordFinish))) ∈ L₁
    rw [chordFlow_trans D hω, chordFlow_self]
    exact (u n).atUpper s
  have hC : IsClosed (chordFlow D 0 1 ⁻¹' L₁) := hc₁.preimage
    ((chordFlow_contMDiff D hω).continuous.comp
      ((continuous_const.prodMk continuous_const).prodMk continuous_id))
  have hg : chordFlow D 0 1 (g.val chordStart) ∈ L₁ := by
    rw [chord_eq_flow D hω g chordFinish]
    exact g.property.2.1
  let x : ↥(L₀ ∩ chordFlow D 0 1 ⁻¹' L₁) := ⟨_, g.property.1, hg⟩
  have hFix : Tendsto (fun n ↦ v n (a n, 0)) p (𝓝 (x : M)) :=
    ha.congr (fun n ↦ (h₀ n (a n)).symm)
  have hc := eventually_connectedNeck_close_of_slice_width hc₀ hC hDisc x v S a hS
    (Eventually.of_forall fun n s _ ↦ ⟨(h₀ n s).symm ▸ (u n).atLower s, h₁ n s⟩) hFix
    (fun δ hδ ↦ (hWidth δ hδ).mono fun n hn s hs t ↦ by
      rw [h₀]
      exact hn s hs t)
  exact hamiltonianStrip_neck_physical_close_of_inverse_flow hω g u S hc

/-- At the two exterior necks the actual asymptotic chords provide exact
anchors. No separate limiting cut slice or discarded-tail premise is needed. -/
theorem hamiltonianStrip_eventually_exterior_close_of_inverse_flow_width
    (hω : form.IsNondegenerate) (hc₀ : IsCompact L₀) (hc₁ : IsClosed L₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (u : X → Strip D input output) (a b : X → CI)
    (hL : ∀ δ > 0, ∀ᶠ n in p, ∀ s ≤ a n, ∀ t : CI,
      dist (chordFlow D t.val 0 ((u n).map (s, t))) ((u n).map (s, chordStart)) < δ)
    (hR : ∀ δ > 0, ∀ᶠ n in p, ∀ s ≥ b n, ∀ t : CI,
      dist (chordFlow D t.val 0 ((u n).map (s, t))) ((u n).map (s, chordStart)) < δ) :
    (∀ ε > 0, ∀ᶠ n in p, ∀ s ≤ a n, ∀ t : CI, dist ((u n).map (s, t)) (output.val t) < ε) ∧
    (∀ ε > 0, ∀ᶠ n in p, ∀ s ≥ b n, ∀ t : CI, dist ((u n).map (s, t)) (input.val t) < ε) := by
  exact ⟨hamiltonianStrip_eventually_connectedNeck_close_of_inverse_flow_width
    hω hc₀ hc₁ hDisc output u (fun n ↦ Iic (a n)) (fun _ ↦ chordStart)
    (Eventually.of_forall fun n ↦ ⟨isPreconnected_Iic, (a n).property.1⟩)
    (tendsto_const_nhds.congr fun n ↦ ((u n).atOutput chordStart).symm) hL,
    hamiltonianStrip_eventually_connectedNeck_close_of_inverse_flow_width
    hω hc₀ hc₁ hDisc input u (fun n ↦ Ici (b n)) (fun _ ↦ chordFinish)
    (Eventually.of_forall fun n ↦ ⟨isPreconnected_Ici, (b n).property.2⟩)
    (tendsto_const_nhds.congr fun n ↦ ((u n).atInput chordStart).symm) hR⟩

end JainFirst.Floer.V4
