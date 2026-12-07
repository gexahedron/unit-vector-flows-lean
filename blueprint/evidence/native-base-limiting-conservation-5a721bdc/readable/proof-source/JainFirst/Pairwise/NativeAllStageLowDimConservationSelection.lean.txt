module

public import JainFirst.Pairwise.NativeAllStageLowDimConservation
public import JainFirst.Pairwise.NativeBaseStageLimitingEnergyBound

/-!
# One original all-stage extraction and its conserved limit

The actual base-product energy bound and the existing proper-stage bound
give one fixed-index bound for the complete original family. One invocation
of the member's ordered-level theorem fixes its cost before every stage,
full chord pair and source sequence.

At full index one or two the original selected profiles then construct their
conserved final limit. The original subsequence, centres and profiles and
the further disc subsequence are all displayed explicitly and retained.
No prescribed energy cutoff, base exclusion, class identity or separately
chosen limit is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeAllStageLowDimConservation

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients TrineAmbient
open NativeBaseStageLimiting NativeSelectedStageLowDimConservation
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ) (S : LocalIndexSystem (F.data aL) δ)

/-- One nonnegative fixed-index energy bound precedes every original
stage, including the base, and every full chord pair and strip. -/
theorem allStage_fixedIndex_uniform_energy_bound (k : ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (stage : Finset E)
      (input output : mixedStageChord G (P.data stage) stage)
      (u : Strip (P.data stage) input output),
      retainedAllStageIndex G φ P hw S u = k → u.energy ≤ B := by
  obtain ⟨B₀, hB₀, hBase⟩ := base_fixedIndex_uniform_energy_bound G φ P S k
  obtain ⟨B₁, hB₁, hProper⟩ := nativeSelectedStage_fixedIndex_uniform_energy_bound G φ P hw k
  refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), ?_⟩
  intro stage input output u hk
  by_cases hs : stage = ∅
  · subst stage
    have hIndex : baseIndex G φ P S u = k := by
      simpa only [retainedAllStageIndex_base] using hk
    exact (hBase input output u hIndex).trans (le_max_left _ _)
  · have hIndex : (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index = k := by
      simpa only [retainedAllStageIndex_proper G φ P hw S hs] using hk
    exact (hProper stage hs input output u hIndex).trans (le_max_right _ _)

/-- One original member supplies a single cost for all actual stages.
The fixed-index energy bound is proved before the chords and source
sequence, and the original full ordered profiles are then constructed. -/
theorem allStage_orderedSelectedProfiles (k : ℤ) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (stage : Finset E) (input output : mixedStageChord G (P.data stage) stage)
        (u : ℕ → Strip (P.data stage) input output),
        (∀ n, retainedAllStageIndex G φ P hw S (u n) = k) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
          (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ),
          (N : ℝ) * χ ≤ B ∧
          OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage)
            χ u σ c (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap) := by
  obtain ⟨χ, hχ, hExtract⟩ := memberOrderedLevels G φ axes F aL P
  obtain ⟨B, hB, hBound⟩ := allStage_fixedIndex_uniform_energy_bound G φ P hw S k
  refine ⟨χ, hχ, B, hB, ?_⟩
  intro stage input output u hk
  exact hExtract stage input output u B fun n ↦ hBound stage input output (u n) (hk n)

/-- Every original low-dimensional source sequence constructs its full
conserved limit, with one preselected all-stage cost and energy bound.
The original `σ`, `c` and `p` and the final restriction `τ` remain explicit.
Energy and the full signed integral class belong to that same limit. -/
theorem allStage_lowDim_conservation
    (hRegular : RetainedRegular G φ P hw) (k : ℤ) (hkLow : k = 1 ∨ k = 2) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (stage : Finset E) (input output : mixedStageChord G (P.data stage) stage)
        (u : ℕ → Strip (P.data stage) input output),
        (∀ n, retainedAllStageIndex G φ P hw S (u n) = k) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
          (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
          (τ : ℕ → ℕ) (hτ : StrictMono τ)
          (b : Option (SelectedBoundaryDisc G (P.data stage) stage)),
          (N : ℝ) * χ ≤ B ∧
          OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage)
            χ u σ c (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap) ∧
          SelectedDiscAlternative G φ p τ b ∧
          OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u (σ ∘ τ)
            (fun i ↦ c i ∘ τ)
            (fun i ↦ (restrictedProfiles G p hτ i).concentration)
            (fun i ↦ (restrictedProfiles G p hτ i).strip.complexMap) ∧
          (b ≠ none → k = 2) ∧
          (∀ n, (u n).energy = (∑ i, (p i).strip.energy) + optionalDiscEnergy G b) ∧
          Tendsto (fun n ↦ (u (σ (τ n))).energy) atTop
            (𝓝 ((∑ i, (p i).strip.energy) + optionalDiscEnergy G b)) ∧
          ∀ᶠ n in atTop, (u (σ (τ n))).polygonClass =
            (∑ i, (p i).strip.polygonClass) + optionalDiscClass G b := by
  obtain ⟨χ, hχ, B, hB, hExtract⟩ := allStage_orderedSelectedProfiles G φ P hw S k
  refine ⟨χ, hχ, B, hB, ?_⟩
  intro stage input output u hk
  obtain ⟨N, σ, c, p, hBudget, hLevels⟩ := hExtract stage input output u hk
  obtain ⟨τ, hτ, b, hAlternative, hOrdered, hTwo, hEnergy, hLimit, hClass⟩ :=
    allStage_lowDim_selected_conservation G φ P hw S hRegular u k hkLow hk hχ p hLevels
  exact ⟨N, σ, c, p, τ, hτ, b, hBudget, hLevels, hAlternative, hOrdered,
    hTwo, hEnergy, hLimit, hClass⟩

end JainFirst.Pairwise.NativeAllStageLowDimConservation
