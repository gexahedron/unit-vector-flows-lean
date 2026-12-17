module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetDifference
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces

/-! Read the original full continuation end certificates at their unchanged weight. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

section NativeContinuation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} [FiniteDimensional ℝ A]
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval, M)}

/-- Read one original native continuation end certificate in the chosen
smooth ambient embedding, without changing its rate or end profile. -/
theorem ambientTailJets_of_continuationEndJetsAt
    (v : ContinuationStrip K lower upper input output)
    {out : Bool} {g : C(ChordInterval, M)} {rate : ℝ}
    (hv : ContinuationEndJetsAt v out g rate)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    AmbientTailJets (i ∘ stripMap v.map)
      (fun z : Point ↦ i (g (chordParameter z.2))) out rate := by
  intro k
  obtain ⟨C, R, hC, hR, hB⟩ := hv.1 i hi k
  exact ⟨C, R, hC, hR, fun z hz hs ↦ hB z.1 z.2 hz hs⟩

/-- Read the published continuation end jets in a fixed smooth ambient
embedding, using one rate above the same retained weight on both ends. -/
theorem ambientTailJets_of_continuationFullEndJets
    (v : ContinuationStrip K lower upper input output) {δ : ℝ}
    (hv : ContinuationStripFullEndJets v δ)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    ∃ rate > δ, ∀ out,
      AmbientTailJets (i ∘ stripMap v.map)
        (fun z : Point ↦ i ((if out then output else input) (chordParameter z.2))) out rate := by
  obtain ⟨rp, rn, _, _, hδp, hδn, hp, hn, _⟩ := hv
  refine ⟨min rp rn, lt_min hδp hδn, ?_⟩
  intro out
  cases out
  · apply AmbientTailJets.mono_rate (r := rp) _ (min_le_left _ _)
    intro k
    obtain ⟨C, R, hC, hR, hB⟩ := hp.1 i hi k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ hB z.1 z.2 hz hs⟩
  · apply AmbientTailJets.mono_rate (r := rn) _ (min_le_right _ _)
    intro k
    obtain ⟨C, R, hC, hR, hB⟩ := hn.1 i hi k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ hB z.1 z.2 hz hs⟩

end NativeContinuation

end JainFirst.Unconditional.ContinuationNearbyCoordinates
