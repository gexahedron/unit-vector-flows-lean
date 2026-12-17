module

public import JainFirst.Pairwise.NativeSelectedStageConcentrationBudget
public import JainFirst.Pairwise.NativeSelectedStageMatchedProfiles

/-!
# Matched ordinary native profiles with their actual physical mass budget

The ordered native profiles, full chord matching and sharp local concentration
costs are now constructed together. The same source subsequence and
profiles retain their filled strips, local value convergence, exhausted
source remainder, no concentration off the finite sets, and the full
physical budget. The weight and indices in the final export are exactly
the retained `StageWeight` and `selectedSection` derivatives.

This estimates the source mass of every retained concentration point; it
does not identify a complete tree of components or prove additivity of
the retained Fredholm indices.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeStageConcentration

open Floer Floer.V4
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- Every supplied nonempty selection from the full ordered-level theorem
has full chord matching and the sharp physical budget on those exact
profiles, centres and source subsequence. In particular its already-proved
all-chart-jet convergence is retained without making any new extraction. -/
theorem ordinaryStage_ordered_profiles_matching_and_budget
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    {input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip (P.data s) input output} {N : ℕ}
    {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hLevels : OrderedLevelsAlong (P.data s) G.vertexConstraint (edgeStage s) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) :
    (∑ i, ((p i).strip.energy + ∑ z ∈ (p i).concentration, cost z)) ≤ A ∧
      output = (p 0).output ∧
      (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
      (p (Fin.last N)).input = input := by
  have hSharp := selectedProfiles_ordered_sum_energy_add_sum_cost_le φ hχ p
    (fun n ↦ hA (σ n)) hLevels.2.1.1
  exact ⟨hSharp, ordinaryStage_selected_profile_endpoints G φ P
    (fun n ↦ hA (σ n)) p hLevels.2.1.1 hLevels.2.2.2⟩

/-- At any actual stage, the selected nonempty matched profiles and all
their concentration charges share the original source energy bound.
Neither matching nor a physical-mass inequality is supplied as a premise. -/
theorem ordinaryStage_matched_profiles_with_budget
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) :
    ∃ χ > (0 : ℝ), ∀ (s : Finset E)
      (input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
      (u : ℕ → Strip (P.data s) input output) (A : ℝ),
      (∀ n, (u n).energy ≤ A) → (∀ n, (u n).Nonstationary) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
        (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
        ((N + 1 : ℕ) : ℝ) * χ ≤ A ∧
        NativeSelectedProfilesAlong G χ u σ c p ∧
        (∑ i, ((p i).strip.energy + ∑ z ∈ (p i).concentration, cost z)) ≤ A ∧
        output = (p 0).output ∧
        (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
        (p (Fin.last N)).input = input := by
  obtain ⟨χ, hχ, hExtract⟩ := ordinaryStage_nonstationary_matched_profiles G φ P
  refine ⟨χ, hχ, ?_⟩
  intro s input output u A hA hu
  obtain ⟨N, σ, c, p, hBudget, hLevels, hOut, hMatch, hIn⟩ :=
    hExtract s input output u A hA hu
  have hSharp := selectedProfiles_ordered_sum_energy_add_sum_cost_le φ hχ p
    (fun n ↦ hA (σ n)) hLevels.2.1.1
  exact ⟨N, σ, c, p, hBudget, hLevels, hSharp, hOut, hMatch, hIn⟩

/-- One bound, selected before every proper stage and full chord pair,
bounds every source of the specified original retained index. The sharp
physical budget is the actual energy of `u 0`, not a larger prescribed
cutoff: same-ended retained-index equality gives that energy for every
source strip. The same matched profiles and complete ends are retained. -/
theorem ordinaryStage_fixedIndex_matched_profiles_with_budget
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (k : ℤ) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (s : Finset E) (hs : s ≠ ∅)
        (input output : mixedStageChord G (P.data s) s)
        (u : ℕ → Strip (P.data s) input output),
        (∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = k) →
        (∀ n, (u n).Nonstationary) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
          (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
          ((N + 1 : ℕ) : ℝ) * χ ≤ B ∧
          NativeSelectedProfilesAlong G χ u σ c p ∧
          (∑ i, ((p i).strip.energy + ∑ z ∈ (p i).concentration, cost z)) ≤ (u 0).energy ∧
          (u 0).energy ≤ B ∧
          output = (p 0).output ∧
          (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
          (p (Fin.last N)).input = input := by
  obtain ⟨χ, hχ, hExtract⟩ := ordinaryStage_matched_profiles_with_budget G φ P
  obtain ⟨B, hB, hBound⟩ := nativeSelectedStage_fixedIndex_uniform_energy_bound G φ P hw k
  refine ⟨χ, hχ, B, hB, ?_⟩
  intro s hs input output u hk hu
  have hEnergy (n : ℕ) : (u n).energy = (u 0).energy :=
    nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs (u n) (u 0)
      ((hk n).trans (hk 0).symm)
  obtain ⟨N, σ, c, p, hBudget, hLevels, hSharp, hOut, hMatch, hIn⟩ :=
    hExtract s input output u (u 0).energy (fun n ↦ (hEnergy n).le) hu
  have hSource := hBound s hs input output (u 0) (hk 0)
  exact ⟨N, σ, c, p, hBudget.trans hSource, hLevels, hSharp, hSource, hOut, hMatch, hIn⟩

end JainFirst.Pairwise.NativeStageConcentration
