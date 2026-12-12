module

public import JainFirst.Unconditional.MovingHomotopyLevels.Values
public import JainFirst.Unconditional.MovingHomotopyLevels.Ordered
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets

/-! The convergence data of one level on a specified subsequence. Refinement preserves the chosen map and the entire exceptional set. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage Floer Extraction.SmallEnergy

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

/-- Original maps translated by the centres on the selected subsequence. -/
def maps (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ) : R2 → M :=
  stripMap (compactStripShift (s n) (u (σ n)).map)

/-- Each level retains the physical equation and both physical boundary traces.
Derivatives of every order converge in the original charts even at the edges. -/
def Profile (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    (K : Set M) (δ B : ℝ) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (D' : ContinuationData form) (L : ℝ → Set M) (Z : Finset R2) (v : R2 → M) : Prop :=
  Concentrates (D := D ∘ σ) (low := low ∘ σ) (high := fun _ _ ↦ U)
    (x := x ∘ σ) (y := y ∘ σ) (fun n ↦ u (σ n)) s id Z δ B ∧
  MapsTo v (closedStrip ∩ (Z : Set R2)ᶜ) K ∧
  TendstoLocallyUniformlyOn (maps u σ s) v atTop (closedStrip ∩ (Z : Set R2)ᶜ) ∧
  CompactHomotopyEquationPassage.SmoothJets I (maps u σ s) v (Z : Set R2)ᶜ ∧
  (∀ z ∈ openStrip ∩ (Z : Set R2)ᶜ, ContinuationChordEnds.ContinuationEquationAt D' v z) ∧
  (∀ z ∈ closedStrip ∩ (Z : Set R2)ᶜ, z.2 = 0 → v z ∈ L z.1) ∧
  (∀ z ∈ closedStrip ∩ (Z : Set R2)ᶜ, z.2 = 1 → v z ∈ U)

theorem Profile.keep {u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)}
    {K : Set M} {δ B : ℝ} {σ τ : ℕ → ℕ} {s : ℕ → ℝ}
    {D' : ContinuationData form} {L : ℝ → Set M} {Z : Finset R2} {v : R2 → M}
    (h : Profile u K δ B σ s D' L Z v) (hτ : StrictMono τ) :
    Profile u K δ B (σ ∘ τ) (s ∘ τ) D' L Z v := by
  obtain ⟨⟨hZ,hB,hbig,hsmall⟩,hK,hv,⟨hs,hj⟩,he,h₀,h₁⟩ := h
  refine ⟨⟨hZ,hB,?_,?_⟩,hK,level_window_convergence_subsequence hv hτ,
    ⟨hs,fun p k ↦ level_window_convergence_subsequence (hj p k) hτ⟩,he,h₀,h₁⟩
  · exact fun z hz r hr ↦ hτ.tendsto_atTop.eventually (hbig z hz r hr)
  intro z hz
  obtain ⟨r,hr,h⟩ := hsmall z hz
  exact ⟨r,hr,hτ.tendsto_atTop.eventually h⟩

end JainFirst.Unconditional.MovingHomotopyLevels
