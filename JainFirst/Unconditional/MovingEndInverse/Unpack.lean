module

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! Index the nonempty list of levels by a successor natural number. -/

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

theorem ordered_nonempty {ι : Type} [Fintype ι] [Nonempty ι]
    {a : ι → ℕ → ℝ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {Q : ι → (ℕ → ℕ) → Prop}
    {f : ℕ → ℝ → ℝ} {χ B : ℝ} (h : Ordered a P Q f χ B) :
    ∃ (N n : ℕ) (F : Extra a P N) (e : Fin (n+1) ≃ (ι ⊕ Fin N)),
      (∀ i, Q i F.seq) ∧ Exhausts f F ∧
      (∀ m i j, i < j → F.all (e i) m < F.all (e j) m) ∧
      ∀ i j, i < j → Tendsto (fun m ↦ F.all (e j) m - F.all (e i) m) atTop atTop := by
  obtain ⟨N,F,e,_,hq,he,hi,hd⟩ := h
  have hp : 0 < Fintype.card (ι ⊕ Fin N) := Fintype.card_pos
  generalize Fintype.card (ι ⊕ Fin N) = k at hp e hi hd
  cases k
  · omega
  exact ⟨N,_,F,e,hq,he,hi,hd⟩

end JainFirst.Unconditional.MovingEndInverse
