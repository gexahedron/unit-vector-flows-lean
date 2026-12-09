module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Uniform limits on the original closed width of an actual end. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Uniform convergence to the prescribed chord puts its whole time-target
graph eventually inside every open neighbourhood of that chord graph. -/
theorem eventually_endGraph_mem_of_uniformLimit {M : Type} [MetricSpace M]
    {u : ℝ × ℝ → M} {l : Filter ℝ} (g : C(ChordInterval, M))
    (hu : TendstoUniformlyOn (fun s (t : ChordInterval) ↦ u (s, t)) g l univ)
    {U : Set (ℝ × M)} (hU : IsOpen U)
    (hg : ∀ t : ChordInterval, (t.val, g t) ∈ U) :
    ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, (t, u (s, t)) ∈ U := by
  let graph : ChordInterval → ℝ × M := fun t ↦ (t.val, g t)
  have hc : Continuous graph := continuous_subtype_val.prodMk g.continuous
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range hc).exists_thickening_subset_open hU
    (by rintro _ ⟨t, rfl⟩; exact hg t)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with s hs t ht
  apply hδU
  refine Metric.mem_thickening_iff.2 ⟨graph ⟨t, ht⟩, mem_range_self _, ?_⟩
  simpa [graph, Prod.dist_eq, dist_comm] using hs ⟨t, ht⟩ (mem_univ _)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form)

/-- The same prescribed chord becomes its initial point under reversed
Hamiltonian time transport. This uses only the actual end limit. -/
theorem chordFlowRawEnd_tendsto (hform : form.IsNondegenerate)
    {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁)
    {u : ℝ × ℝ → M} {l : Filter ℝ}
    (hu : TendstoUniformlyOn (fun s (t : ChordInterval) ↦ u (s, t)) g.val l univ) :
    Tendsto (chordFlowRawEnd P u) (l ×ˢ 𝓟 (Icc (0 : ℝ) 1))
      (𝓝 (g.val chordStart)) := by
  let F : ChordInterval × M → M := fun p ↦ chordFlow P p.1.val 0 p.2
  have hc : Continuous F := (chordFlow_contMDiff P hform).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
  have hF := CompactSpace.uniformContinuous_of_continuous hc
  have hg (t : ChordInterval) : F (t, g.val t) = g.val chordStart := by
    dsimp only [F]
    rw [← chord_eq_flow P hform g t, chordFlow_trans P hform, chordFlow_self]
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 hF ε hε
  apply eventually_prod_principal_iff.2
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with s hs t ht
  have hdist : dist ((⟨t, ht⟩ : ChordInterval), g.val ⟨t, ht⟩)
      ((⟨t, ht⟩ : ChordInterval), u (s, t)) < δ := by
    simpa [Prod.dist_eq] using hs ⟨t, ht⟩ (mem_univ _)
  have h := hclose hdist
  rw [hg] at h
  simpa [F, chordFlowRawEnd, dist_comm] using h

end JainFirst.Floer.V4
