module

public import JainFirst.Unconditional.MovingEndInverse.Whole
public import JainFirst.Unconditional.MovingEndInverse.Clear

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! If the zero-centred member consumes the energy, its endpoints are the given paths and the maps converge on the compactification. -/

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

open JainFirst.Unconditional.FixedContinuationFiniteness
variable {i o : C(ChordInterval,M)}
  (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)
  {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2} {X : Layer form}

local notation "saw" => Seen (x := fun _ ↦ i) (y := fun _ ↦ o)
local notation "paid" => Pays (high := fun _ _ ↦ U) (x := fun _ ↦ i) (y := fun _ ↦ o)

theorem sole_limit {N : ℕ} (X : Fin (N+1) → Layer form)
    {q : Fin (N+1) → ℕ → ℝ} (j : Fin (N+1))
    (hf : Fits X i o)
    (hd : ∀ i j, i < j → Tendsto (fun n ↦ q j n - q i n) atTop atTop)
    {F : Set C(ChordInterval,M)} (hF : F.Finite) (ho : o ∈ F) (hi : i ∈ F)
    (hn : NearBetween u σ q F)
    (ha : ∀ n, q j n = 0)
    {δ χ : ℝ} (hδ : 0 < δ) (hχ : 0 < χ) (hr : Recorded u δ σ (q j) (X j))
    (hE : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (X j).strip.energy))
    (hp : ∀ r, r ≠ j → (paid) u χ σ (q r)) :
    (X j).input = i ∧ (X j).output = o ∧
      Tendsto (fun n ↦ (u (σ n)).map) atTop (𝓝 (X j).strip.map) := by
  have hc := clear_principal u ha hδ hr hE
  have hj : ∀ r, r = j := by
    intro r
    by_contra h
    refine no_far_payment u (X := X j) ha hc hE ?_ hχ (hp r h)
    rcases lt_or_gt_of_ne h with h'|h'
    · have ht := hd r j h'
      simp only [ha,zero_sub] at ht
      exact tendsto_atTop_mono (fun _ ↦ neg_le_abs _) ht
    have ht := hd j r h'
    simp only [ha,sub_zero] at ht
    exact tendsto_atTop_mono (fun _ ↦ le_abs_self _) ht
  have hz : ∀ r n, q r n = 0 := fun r n ↦ by rw [hj r,ha]
  have hi' := hf.2.1
  have ho' := hf.1
  rw [hj (Fin.last N)] at hi'
  rw [hj 0] at ho'
  exact ⟨hi',ho',whole_convergence u (X := X j) ha hc ho' hi'
    (end_control u hz hF ho hi hn false) (end_control u hz hF ho hi hn true)⟩


end JainFirst.Unconditional.MovingEndInverse
