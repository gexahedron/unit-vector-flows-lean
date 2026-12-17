module

public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Tube

/-! Restriction of the original realized native section to an open source. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripSectionChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}

/-- Restrict the source and its core, keeping the same maps, frames and section. -/
def restrict (c : StripSectionChart A input output p δ)
    (N : Set (StripW1p δ c.planes p)) : StripSectionChart A input output p δ :=
  { c with region := N, core := c.core ∩ N }

/-- All original native realization clauses persist on an open subregion,
with the original tube, weighted trace and first variation. -/
theorem SectionRealized.restrict {c : StripSectionChart A input output p δ}
    {lower upper : BraneData I M} (h : c.SectionRealized A input output lower upper)
    {N : Set (StripW1p δ c.planes p)} (hN : IsOpen N) (hSub : N ⊆ c.region) :
    (c.restrict N).SectionRealized A input output lower upper := by
  unfold StripSectionChart.SectionRealized at h ⊢
  obtain ⟨hLower, hUpper, hp, hδ, _, _, hDense, hSmooth, hCoordinate, hCore, h₀, h₁,
    hTrace, hVariation, C, hC, hNorm⟩ := h
  refine ⟨hLower, hUpper, hp, hδ, hN, inter_subset_right, ?_, hSmooth.mono hSub, ?_,
    fun b hb ↦ hCore b hb.1, fun b hb ↦ h₀ b hb.1, fun b hb ↦ h₁ b hb.1,
    hTrace, fun b hb ↦ hVariation b hb.1, C, hC, fun b hb ↦ hNorm b (hSub hb)⟩
  · exact fun b hb ↦ hN.closure_inter ⟨hDense (hSub hb), hb⟩
  · obtain ⟨complexJets, hJets, hTube⟩ := hCoordinate
    refine ⟨complexJets, hJets, ?_⟩
    unfold TubularChartRealization at hTube ⊢
    obtain ⟨value, tube, r, hr, hRead, hCoreJet, hTubeSmooth, hMap, hInj⟩ := hTube
    refine ⟨value, tube, r, hr, hRead, fun b hb ↦ hCoreJet b hb.1, hTubeSmooth.mono ?_,
      fun b hb ↦ hMap b (hSub hb), fun b hb ↦ hInj b (hSub hb)⟩
    rintro q ⟨⟨b, hb, hparam⟩, hq⟩
    exact ⟨⟨b, hSub hb, hparam⟩, hq⟩

end JainFirst.NativeInterface.V2.StripSectionChart
