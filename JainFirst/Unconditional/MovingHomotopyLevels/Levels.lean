module

public import JainFirst.Unconditional.MovingHomotopyLevels.Gap
public import JainFirst.Unconditional.MovingHomotopyLevels.Passage
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One ordered family includes the prescribed profiles and all charged autonomous profiles. Every expressed limit, including its set of concentration points, is retained under further refinement. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

/-- Exact autonomous equation and trace on every fixed window eventually. -/
def AutonomousAt (D : ℕ → ContinuationData form) (low : ℕ → ChordInterval → Set M)
    (s : ℕ → ℝ) (P : StripData form) (L₀ : Set M) : Prop :=
  ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop, ∀ q ∈ A,
    AgreesAt (D n) (ContinuationData.ofStripData P) (q+(s n,0)) q ∧
    low n (stripParameter (q.1+s n)) = L₀

theorem AutonomousAt.keep {s : ℕ → ℝ} {P : StripData form} {L₀ : Set M}
    (h : AutonomousAt D low s P L₀) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    AutonomousAt (D ∘ σ) (low ∘ σ) (s ∘ σ) P L₀ :=
  fun A hA ↦ hσ.tendsto_atTop.eventually (h A hA)

def Auxiliary (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    (K : Set M) (δ B χ : ℝ) (P : Bool → StripData form) (left : Bool → Set M)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) : Prop :=
  Pays u χ σ s ∧ ∃ (b : Bool) (Z : Finset R2) (v : R2 → M),
    AutonomousAt (D ∘ σ) (low ∘ σ) s (P b) (left b) ∧
    Profile u K δ B σ s (ContinuationData.ofStripData (P b)) (fun _ ↦ left b) Z v

theorem Auxiliary.keep {u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)}
    {K : Set M} {δ B χ : ℝ} {P : Bool → StripData form} {left : Bool → Set M}
    {σ τ : ℕ → ℕ} {s : ℕ → ℝ} (h : Auxiliary u K δ B χ P left σ s) (hτ : StrictMono τ) :
    Auxiliary u K δ B χ P left (σ ∘ τ) (s ∘ τ) := by
  obtain ⟨hp,b,Z,v,he,hv⟩ := h
  exact ⟨hp.keep hτ,b,Z,v,he.keep hτ,hv.keep hτ⟩

variable {ι : Type} [Fintype ι]

/-- The window mass is computed with the original varying density, on
the actual radius-two Euclidean footprint. -/
def Levels (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    (K : Set M) (δ B χ : ℝ) (P : Bool → StripData form) (left : Bool → Set M)
    (a : ι → ℕ → ℝ) (H : ι → ContinuationData form) (boundary : ι → ℝ → Set M) : Prop :=
  Ordered a (Auxiliary u K δ B χ P left)
    (fun i σ ↦ ∃ Z v, Profile u K δ B σ (a i ∘ σ) (H i) (boundary i) Z v)
    (mass u) χ B

theorem assemble (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    {K : Set M} {δ B χ : ℝ} {P : Bool → StripData form} {left : Bool → Set M}
    {a : ι → ℕ → ℝ} {H : ι → ContinuationData form} {boundary : ι → ℝ → Set M}
    (hχ : 0 < χ) (hB : ∀ n, (u n).energy ≤ B)
    (ha : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    (hQ : ∀ i (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ Z v, Profile u K δ B (σ ∘ τ) (a i ∘ (σ ∘ τ)) (H i) (boundary i) Z v)
    (hRealize : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ,
      Far a σ s → ∀ d > (0 : ℝ), (∀ᶠ n in atTop, d ≤ mass u (σ n) (s n)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Auxiliary u K δ B χ P left (σ ∘ ρ) (s ∘ ρ)) :
    Levels u K δ B χ P left a H boundary := by
  refine ordered u _ _ hχ hB ha hQ ?_ (fun _ _ h ↦ h.1)
    (fun _ _ _ hτ _ h ↦ h.keep hτ) hRealize
  rintro i σ τ _ hτ ⟨Z,v,hv⟩
  exact ⟨Z,v,hv.keep hτ⟩

end JainFirst.Unconditional.MovingHomotopyLevels
