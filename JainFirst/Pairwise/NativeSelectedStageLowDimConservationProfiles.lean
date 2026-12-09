module

public import JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles

/-!
# Restricting the original ordered profile selection

The final disc extraction may refine the principal-level subsequence. This
restriction keeps the actual filled strips, both complete chord ends, every
concentration point and every centre. The full ordered-level statement,
including convergence of all chart jets, passes to the same restriction.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageLowDimConservation

open Floer Floer.V4 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype E]
  (G : Graph V E)
  {datum : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : mixedStageChord G datum stage}
  {u : ℕ → Strip datum input output} {N : ℕ}
  {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}

/-- Restriction of the supplied profiles, with the original full maps and
ends. The new source is literally `u ∘ (σ ∘ τ)` and its centres are `c i ∘ τ`. -/
def restrictedProfiles
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    ∀ i, ActualStageSelectedProfile G (u ∘ (σ ∘ τ)) (c i ∘ τ) χ :=
  fun i ↦ (p i).subsequence hτ.tendsto_atTop

@[simp] theorem restrictedProfiles_input
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (i : Fin N) :
    (restrictedProfiles G p hτ i).input = (p i).input := rfl

@[simp] theorem restrictedProfiles_output
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (i : Fin N) :
    (restrictedProfiles G p hτ i).output = (p i).output := rfl

@[simp] theorem restrictedProfiles_strip
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (i : Fin N) :
    (restrictedProfiles G p hτ i).strip = (p i).strip := rfl

@[simp] theorem restrictedProfiles_concentration
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (i : Fin N) :
    (restrictedProfiles G p hτ i).concentration = (p i).concentration := rfl

/-- The native selected-level clauses are projections of the full original
ordered-level output; no profiles or centres are selected again. -/
theorem nativeSelection_of_ordered
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong datum G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) :
    NativeSelectedProfilesAlong G χ u σ c p :=
  ⟨hLevels.1, hLevels.2.1, fun i ↦ (hLevels.2.2.1 i).2.1, hLevels.2.2.2⟩

/-- The same filled maps and concentration sets still satisfy the complete
ordered-level contract after a common restriction, including all chart jets.
Only the source index and the original centre sequences are composed with `τ`. -/
theorem orderedSelection_restrict
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong datum G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    OrderedLevelsAlong datum G.vertexConstraint (edgeStage stage) χ u (σ ∘ τ)
      (fun i ↦ c i ∘ τ)
      (fun i ↦ (restrictedProfiles G p hτ i).concentration)
      (fun i ↦ (restrictedProfiles G p hτ i).strip.complexMap) := by
  refine ⟨hLevels.1.comp hτ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact (hLevels.2.1.1 i j hij).comp hτ.tendsto_atTop
  · exact hτ.tendsto_atTop.eventually hLevels.2.1.2
  · intro i
    obtain ⟨hCarries, hNo, hLimit⟩ := hLevels.2.2.1 i
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨R, hR, hMass⟩ := hCarries
      exact ⟨R, hR, hτ.tendsto_atTop.eventually hMass⟩
    · refine ⟨hNo.1, ?_⟩
      intro δ hδ z hz
      obtain ⟨r, hr, hMass⟩ := hNo.2 δ hδ z hz
      exact ⟨r, hr, hτ.tendsto_atTop.eventually hMass⟩
    · exact ⟨nativeProfileLocallyUniformOn_subsequence hLimit.1 hτ.tendsto_atTop,
        hLimit.2.1, hLimit.2.2.1, hLimit.2.2.2.1, hLimit.2.2.2.2.1,
        fun q k ↦ nativeProfileLocallyUniformOn_subsequence
          (hLimit.2.2.2.2.2 q k) hτ.tendsto_atTop⟩
  · intro η hη
    obtain ⟨R, hR, hMass⟩ := hLevels.2.2.2 η hη
    exact ⟨R, hR, hτ.tendsto_atTop.eventually hMass⟩

end JainFirst.Pairwise.NativeSelectedStageLowDimConservation
