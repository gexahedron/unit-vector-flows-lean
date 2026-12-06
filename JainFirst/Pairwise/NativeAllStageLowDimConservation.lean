module

public import JainFirst.Pairwise.NativeBaseStageLimitingConservation
public import JainFirst.Pairwise.NativeBaseStageLimitingSelection

/-!
# Original low-dimensional conservation at every ordinary stage

The base stage uses the actual normalized product section constructed from
the retained local index witnesses. Every nonempty stage keeps its existing
selected section unchanged. Their full energy and signed integral-class
conclusions now share one statement on the supplied original ordered profiles.

The initial selector in `NativeBaseStageLimitingSelection` constructs the
local index system at the same original datum and positive weight, while
preserving all previous local-packet, end-gap and base-model conclusions.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold Metric Set TauCeti Topology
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

/-- The actual retained index at every ordinary stage. At the base it
is the full product index realized by `selectedBaseSection`; elsewhere
it is exactly the existing retained section derivative, unchanged. -/
def retainedAllStageIndex {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) : ℤ := by
  by_cases hs : stage = ∅
  · subst stage
    exact baseIndex G φ P S u
  · exact (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index

omit [DecidableEq V] in
@[simp] theorem retainedAllStageIndex_base
    {input output : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) input output) :
    retainedAllStageIndex G φ P hw S u = baseIndex G φ P S u := by
  simp [retainedAllStageIndex]

omit [DecidableEq V] in
/-- On every original proper stage this index is definitionally the
previous retained nonlinear section's index; no chart is replaced. -/
theorem retainedAllStageIndex_proper {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) input output) :
    retainedAllStageIndex G φ P hw S u =
      (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index := by
  simp [retainedAllStageIndex, hs]

omit [DecidableEq V] in
/-- The base branch is also the index of its same actual native section,
with the original full compactified map and realized geometric residual. -/
theorem retainedAllStageIndex_base_actual
    {input output : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) input output) :
    retainedAllStageIndex G φ P hw S u =
      (fderiv ℝ (selectedBaseSection G φ P S hw.1 u).chart.sectionMap
        (selectedBaseSection G φ P S hw.1 u).center).index := by
  rw [retainedAllStageIndex_base, selectedBaseSection_index]

/-- **All-stage conservation.** Every original index-one or index-two
ordered selection, including the protected base stage, constructs one final
selection with full original energy and signed integral-class conservation.
The original datum, positive weight, complete chords, profiles, centres,
physical disc and coefficient-bearing class remain the same witnesses. -/
theorem allStage_lowDim_selected_conservation
    (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E}
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (k : ℤ) (hkLow : k = 1 ∨ k = 2)
    (hk : ∀ n, retainedAllStageIndex G φ P hw S (u n) = k)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : OrderedLevelsAlong (P.data stage) G.vertexConstraint (edgeStage stage) χ u σ c
      (fun i ↦ (p i).concentration) (fun i ↦ (p i).strip.complexMap)) :
    ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ) (b : Option (SelectedBoundaryDisc G (P.data stage) stage)),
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
  by_cases hs : stage = ∅
  · subst stage
    apply base_lowDim_selected_conservation G φ P S u k hkLow _ hχ p hLevels
    intro n
    simpa only [retainedAllStageIndex_base] using hk n
  · apply ordinaryStage_lowDim_selected_conservation G φ P hw hRegular hs u k hkLow _ hχ p hLevels
    intro n
    simpa only [retainedAllStageIndex_proper G φ P hw S hs] using hk n

end JainFirst.Pairwise.NativeAllStageLowDimConservation
