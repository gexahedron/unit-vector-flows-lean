module

public import JainFirst.Unconditional.MovingEndInverse.Layer
public import JainFirst.Unconditional.MovingEndInverse.Regions

/-! Keep the concentration thresholds on the same sequence as the completed levels. -/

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

variable {i o : C(ChordInterval,M)}
  (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) i o)

def Recorded (δ : ℝ) (σ : ℕ → ℕ) (a : ℕ → ℝ) (X : Layer form) : Prop :=
  ∃ Z : Finset R2, Seen (x := fun _ ↦ i) (y := fun _ ↦ o) u σ a Z X.strip ∧
    ∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ q in relativeBall z r, continuationDensity (D (σ n)) (u (σ n)).map (q+(a n,0))

variable {u} in
theorem Recorded.observed {δ : ℝ} {σ : ℕ → ℕ} {a : ℕ → ℝ} {X : Layer form}
    (h : Recorded u δ σ a X) : Observed u σ a X := by
  obtain ⟨Z,hZ,_⟩ := h
  exact ⟨Z,hZ⟩

theorem record_bundle {δ B : ℝ} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {A : ContinuationData form} {l : ChordInterval → Set M}
    {K : Set M} {Z : Finset R2} {v : R2 → M}
    (h : Profile (D := D) (low := low) (x := fun _ ↦ i) (y := fun _ ↦ o)
      u K δ B σ a A (l ∘ stripParameter) Z v)
    {i' o' : C(ChordInterval,M)}
    (w : ContinuationStrip A l (fun _ ↦ U) i' o')
    (hw : Seen (x := fun _ ↦ i) (y := fun _ ↦ o) u σ a Z w)
    (ρ : ℝ → ℝ) (r s : ℝ) :
    Recorded u δ σ a (bundle w ρ r s) :=
  ⟨Z,hw,h.1.2.2.1⟩

end JainFirst.Unconditional.MovingEndInverse
