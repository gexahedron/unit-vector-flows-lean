module

public import JainFirst.StableExtraction2Accounting

/-! Extract the central and finitely many autonomous levels on one actual
refinement of an already chosen subsequence. Taking that refinement preserves
the established window limits and the prescribed limits of the shift functions. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

/-- Finite extraction relative to an already selected sequence. In particular
one can start with the actual central limit and afterwards extract all the
autonomous ends, while still retaining the central subsequence by composition. -/
theorem exists_common_level_subsequence_from
    {ι : Type*} (levels : Finset ι) {Q : ι → (ℕ → ℕ) → Prop}
    (σ₀ : ℕ → ℕ) (hσ₀ : StrictMono σ₀)
    (hKeep : ∀ i ∈ levels, ∀ σ τ : ℕ → ℕ,
      StrictMono σ → StrictMono τ → Q i σ → Q i (σ ∘ τ))
    (hExtract : ∀ i ∈ levels, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Q i (σ ∘ τ)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ₀ ∘ τ) ∧ ∀ i ∈ levels, Q i (σ₀ ∘ τ) := by
  obtain ⟨τ,hτ,hQ⟩ := StableExtraction.exists_common_subsequence levels
    (P := fun i σ ↦ Q i (σ₀ ∘ σ))
    (fun i hi σ ρ hσ hρ hQ ↦ by
      simpa only [Function.comp_assoc] using hKeep i hi (σ₀ ∘ σ) ρ (hσ₀.comp hσ) hρ hQ)
    (fun i hi σ hσ ↦ by
      obtain ⟨ρ,hρ,hQ⟩ := hExtract i hi (σ₀ ∘ σ) (hσ₀.comp hσ)
      exact ⟨ρ,hρ,by simpa only [Function.comp_assoc] using hQ⟩)
  exact ⟨τ,hτ,hσ₀.comp hτ,hQ⟩

/-- Fixed-window convergence survives the same refinement for values and for
each indexed chart jet, without changing its limit or shrinking its window. -/
theorem level_window_convergence_subsequence
    {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {u : ℕ → X → Y} {v : X → Y} {W : Set X}
    (h : TendstoLocallyUniformlyOn u v atTop W) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    TendstoLocallyUniformlyOn (u ∘ τ) v atTop W := by
  intro U hU z hz
  obtain ⟨S,hS,hclose⟩ := h U hU z hz
  exact ⟨S,hS,hτ.tendsto_atTop.eventually hclose⟩

/-- The same refinement preserves a zero central shift, an escaping end's
limit, or an already known separation limit between two shifts. -/
theorem level_shift_tendsto_subsequence
    {a : ℕ → ℝ} {l : Filter ℝ} (h : Tendsto a atTop l)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) : Tendsto (a ∘ τ) atTop l :=
  h.comp hτ.tendsto_atTop

/-- A direct choice of all locally uniform window limits on the same
refinement, even though the window and limit map may differ with the level. -/
theorem exists_common_window_limits_from
    {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (levels : Finset ι) (σ₀ : ℕ → ℕ) (hσ₀ : StrictMono σ₀)
    (u : ι → ℕ → X → Y) (W : ι → Set X)
    (hExtract : ∀ i ∈ levels, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (ρ : ℕ → ℕ) (v : X → Y), StrictMono ρ ∧
        TendstoLocallyUniformlyOn (u i ∘ (σ ∘ ρ)) v atTop (W i)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ₀ ∘ τ) ∧
      ∀ i ∈ levels, ∃ v : X → Y, TendstoLocallyUniformlyOn (u i ∘ (σ₀ ∘ τ)) v atTop (W i) := by
  apply exists_common_level_subsequence_from levels
    (Q := fun i σ ↦ ∃ v : X → Y, TendstoLocallyUniformlyOn (u i ∘ σ) v atTop (W i)) σ₀ hσ₀
  · intro i _ σ ρ _ hρ h
    obtain ⟨v,hv⟩ := h
    exact ⟨v,by simpa only [Function.comp_assoc] using level_window_convergence_subsequence hv hρ⟩
  · intro i hi σ hσ
    obtain ⟨ρ,v,hρ,hv⟩ := hExtract i hi σ hσ
    exact ⟨ρ,hρ,v,hv⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_common_level_subsequence_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_common_level_subsequence_from

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.level_window_convergence_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.level_window_convergence_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.level_shift_tendsto_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.level_shift_tendsto_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_common_window_limits_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_common_window_limits_from
