module
public import JainFirst.Unconditional.MovingTotalHomotopy.Gap
public import JainFirst.Unconditional.MovingEndInverse.Seen
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence

public import JainFirst.Unconditional.MovingEndInverse.Profile

/-! Use each unpunctured limit on the full physical strip, including its boundary. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels ContinuationRemovable ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable {u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)}
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2}
  {A : ContinuationData form} {l h : ChordInterval → Set M}
  {i o : C(ChordInterval,M)} {w : ContinuationStrip A l h i o}


open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.MovingTotalHomotopy

theorem Seen.reading (h : Seen u σ a ∅ w) :
    CompactReading (fun n ↦ (u (σ n)).map) a w.map := by
  intro K hK hs
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (h.values.mono fun z hz ↦ ⟨hs hz,by simp⟩)

theorem Seen.close_ends (hs : Seen u σ a ∅ w)
    (ha : Tendsto a atTop atBot ∨ Tendsto a atTop atTop)
    {p : C(ChordInterval × ChordInterval,M)} {ε : ℝ}
    (hd : ∀ᶠ n in atTop, dist (u (σ n)).map p ≤ ε) :
    ∀ t : ChordInterval, dist (w.map (chordStart,t)) (w.map (chordFinish,t)) ≤ ε+ε := by
  apply escaping_endpoints_close (u := fun n ↦ (u (σ n)).map) ha hd
  intro s t
  have ht := hs.reading.tendsto_at (q := (s,(t : ℝ))) t.property
  have hread : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  simpa only [stripMap, Prod.fst_add, Prod.snd_add, add_zero, hread] using ht

end JainFirst.Unconditional.MovingEndInverse
