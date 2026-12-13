module
public import JainFirst.Unconditional.MovingTotalHomotopy.Paths
public import JainFirst.Unconditional.MovingTotalHomotopy.Punctures
public import JainFirst.Floer.ContinuationZeroEnergy

public import JainFirst.Unconditional.MovingEndInverse.Vanishing
import all JainFirst.StripCompactnessRescaling

public import JainFirst.Unconditional.MovingEndInverse.Recorded

/-! Recover the ordered pair in the original sequence with no exceptional points. -/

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


variable {n : ℕ} (X : Fin (n+1) → Layer form) {i o : C(ChordInterval,M)}


variable (u : ∀ m, ContinuationStrip (D m) (low m) (fun _ ↦ U) i o)

def Reads (σ : ℕ → ℕ) (a b : ℕ → ℝ) (P Q : Layer form) : Prop :=
  P.output = o ∧ P.input = Q.output ∧ Q.input = i ∧
  Seen (x := fun _ ↦ i) (y := fun _ ↦ o) u σ a ∅ P.strip ∧
  Seen (x := fun _ ↦ i) (y := fun _ ↦ o) u σ b ∅ Q.strip ∧
  Tendsto (fun m ↦ (u (σ m)).energy) atTop (𝓝 (P.strip.energy + Q.strip.energy))

theorem reads_pair {σ : ℕ → ℕ} (a : Fin (n+1) → ℕ → ℝ)
    (h : Fits X i o) (hd : ∀ j k, j < k → Tendsto (fun m ↦ a k m - a j m) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ j, Recorded u δ σ (a j) (X j))
    (hE : Tendsto (fun m ↦ (u (σ m)).energy) atTop (𝓝 (∑ j, (X j).strip.energy)))
    {j k : Fin (n+1)} (hj : j < k)
    (hz : ∀ t, t ≠ j → t ≠ k → (X t).strip.energy = 0) :
    Reads u σ (a j) (a k) (X j) (X k) := by
  have hs : ∀ j k, j ≠ k → Tendsto (fun m ↦ |a j m - a k m|) atTop atTop := by
    intro x y he
    rcases lt_or_gt_of_ne he with hl | hl
    · exact tendsto_atTop_mono (fun m ↦ by
        rw [abs_sub_comm]; exact le_abs_self _) (hd x y hl)
    exact tendsto_atTop_mono (fun m ↦ le_abs_self _) (hd y x hl)
  have hc := unpunctured u a hs X hδ hf hE
  obtain ⟨hl,hm,hr⟩ := pair_paths X h hj hz
  rw [pair_energy X j k hj.ne hz] at hE
  exact ⟨hl,hm,hr,hc j,hc k,hE⟩

end JainFirst.Unconditional.MovingEndInverse
