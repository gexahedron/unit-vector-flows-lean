module

public import JainFirst.Unconditional.ContinuationChordEnds.Families
public import JainFirst.Unconditional.ContinuationChordEnds.Reading
public import JainFirst.Floer.StripParameterTopology

/-!
# Complete endpoints of each actual native continuation strip

This is the original `ContinuationBreakingFrames.exists_endChords_of_levels`
argument, with its compact-image step derived from the native compactified map.
It therefore applies to the actual noncompact moving ambient as well as the
compact sphere products, without assuming the ambient itself is compact.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip

section Chords

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- **The two ends of a `K`-strip are complete chords.** If every limit level of `K` with the tracks
`lower`, `upper` completes at complete chords of `ANeg`, `APos` (the published
`LimitLevelsComplete`), then the output of every `K`-strip is a chord of `ANeg` and its input a
chord of `APos` (the strip map of `w` is such a limit level; the limits are its end values). -/
theorem exists_endChords_of_native {K : ContinuationData form}
    {lower upper : ChordInterval → Set M} {ANeg APos : StripData form} {L0N L1N L0P L1P : Set M}
    (hL : ContinuationChordEnds.LimitLevelsComplete K lower upper ANeg APos L0N L1N L0P L1P)
    {input output : C(ChordInterval, M)} (w : ContinuationStrip K lower upper input output) :
    ∃ (xNeg : HamiltonianChord ANeg L0N L1N) (xPos : HamiltonianChord APos L0P L1P),
      output = xNeg.val ∧ input = xPos.val := by
  have h0 : chordParameter (0 : ℝ) = chordStart := by ext; simp [chordParameter, projIcc]
  have h1 : chordParameter (1 : ℝ) = chordFinish := by ext; simp [chordParameter, projIcc]
  have hden : ContinuationChordEnds.continuationRawDensity K (stripMap w.map) =
      continuationDensity K w.map :=
    funext fun z ↦
      (ContinuationChordEnds.continuationDensity_eq_continuationRawDensity K w.map z).symm
  have hImage : IsCompact (closure (stripMap w.map '' S₀)) := by
    have hc : IsCompact (range w.map) := isCompact_range w.map.continuous
    apply hc.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun _ hx ↦ by
      obtain ⟨z, _, rfl⟩ := hx
      exact mem_range_self (stripParameter z.1, chordParameter z.2)) hc.isClosed
  obtain ⟨xNeg, xPos, -, hNeg, hPos, -⟩ := hL (stripMap w.map) w.smooth
    (fun z hz ↦ (ContinuationChordEnds.continuationEquationAt_iff K _ z).2 (w.equation z hz))
    (fun z _ hz ↦ by
      change w.map (stripParameter z.1, chordParameter z.2) ∈ lower (stripParameter z.1)
      rw [hz, h0]
      exact w.atLower _)
    (fun z _ hz ↦ by
      change w.map (stripParameter z.1, chordParameter z.2) ∈ upper (stripParameter z.1)
      rw [hz, h1]
      exact w.atUpper _)
    hImage
    (by rw [hden]; exact w.finiteEnergy)
  refine ⟨xNeg, xPos, ?_, ?_⟩
  · ext c
    have hc : (c : ℝ) ∈ Icc (0 : ℝ) 1 := c.2
    have hl : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atBot
        (𝓝 (xNeg.val (chordParameter (c : ℝ)))) := hNeg.tendsto_at hc
    have hw : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atBot
        (𝓝 (w.map (chordStart, chordParameter (c : ℝ)))) :=
      (w.map.continuous.tendsto _).comp
        (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds)
    have he := tendsto_nhds_unique hw hl
    have hcp : chordParameter (c : ℝ) = c := projIcc_val zero_le_one c
    rw [hcp, w.atOutput] at he
    exact he
  · ext c
    have hc : (c : ℝ) ∈ Icc (0 : ℝ) 1 := c.2
    have hl : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atTop
        (𝓝 (xPos.val (chordParameter (c : ℝ)))) := hPos.tendsto_at hc
    have hw : Tendsto (fun s : ℝ ↦ stripMap w.map (s, (c : ℝ))) atTop
        (𝓝 (w.map (chordFinish, chordParameter (c : ℝ)))) :=
      (w.map.continuous.tendsto _).comp
        (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)
    have he := tendsto_nhds_unique hw hl
    have hcp : chordParameter (c : ℝ) = c := projIcc_val zero_le_one c
    rw [hcp, w.atInput] at he
    exact he

end Chords

end JainFirst.Unconditional.ContinuationNearbyCoordinates
