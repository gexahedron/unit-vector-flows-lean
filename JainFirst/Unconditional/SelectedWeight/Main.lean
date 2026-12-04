module

public import JainFirst.Unconditional.SelectedWeight.EndDecay
public import JainFirst.Unconditional.SelectedWeight.Spectral
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness

/-!
# The selected-stage analysis weight: proofs

* `heightWeightCap_exists`: for generic axes one cap `ε(a)`, chosen from the axes alone, such that
  every `δ ∈ (0, ε(a))` is admissible (`HeightChordAdmissible`) for every chord pair of every height
  stage of every member of every class `𝒫(a, F, aL)`, and every actual strip there has the realized
  Fredholm section of the compatible-core theorem at `δ`.
  The cap is the minimum of four positive numbers, all chosen from the reference datum
  `mixedStageRoundData a`: the Fredholm interval of
  `exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts`, the end-model interval of
  `exists_mixedStageCompatibleCore_uniform_endModels`, the spectral bound of
  `exists_reference_spectralCap` and the C¹ rate bound of
  `exists_mixedStageCompatibleCore_memberUniform_C1`.
* `finalStageChordless`: no chords at the full stage when the final supports are disjoint.
* `selectedWeightOrder`: the order of choices axes → cap → local selection below the cap → every
  member → `δ`.

Inputs: the class and its fields `height`, `ends_round` (node `ordinary-stage-data`), the axis
lemmas `genericHeightAxes_nondegenerate`, `genericHeightAxes_finite` (Selection.lean:94, :103) and
`isEmpty_chords_final` (node `ordinary-stage-data--chord-finiteness`, ChordFiniteness.lean:89).
Nothing is assumed about the interior structure of a member: no regularity, no strip finiteness.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.SelectedWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E

/-- Every stage is the base stage, the full stage with disjoint final supports, or a height
stage. -/
theorem stage_trichotomy (s : Finset E) :
    s = ∅ ∨ (s = Finset.univ ∧ FinalDisjoint G) ∨ HeightStage G s := by
  by_cases h₀ : s = ∅
  · exact Or.inl h₀
  · by_cases h₁ : s = Finset.univ ∧ FinalDisjoint G
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr ⟨h₀, h₁⟩)

/-- One cap for all height stages of all members over generic axes. -/
theorem heightWeightCap_exists {a : D → Vec3} (ha : GenericHeightAxes G φ a) :
    ∃ ε : ℝ, HeightWeightCap G φ a ε := by
  have hnd := genericHeightAxes_nondegenerate G φ ha
  have hfin := genericHeightAxes_finite G φ ha
  obtain ⟨ε₁, hε₁, hFred⟩ :=
    exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts G φ a hnd hfin
  obtain ⟨ε₂, hε₂, hModels⟩ := exists_mixedStageCompatibleCore_uniform_endModels G φ a hnd hfin
  obtain ⟨m, hm, gap, hgap⟩ := exists_reference_spectralCap G φ ha
  obtain ⟨γ, hγ, hDecay⟩ := exists_mixedStageCompatibleCore_memberUniform_C1 G φ a hnd hfin
  refine ⟨min (min ε₁ ε₂) (min m γ), lt_min (lt_min hε₁ hε₂) (lt_min hm hγ), ?_⟩
  intro δ hδ hδε εL F aL P s hs i o
  have h₁ : δ < ε₁ := hδε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : δ < ε₂ := hδε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : δ < m := hδε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : δ < γ := hδε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hH := P.height s hs
  have hRound := P.ends_round s hs
  have hchord (g : mixedStageChord G (P.data s) s) :
      HeightChordAdmissible G φ (P.data s) s g δ := by
    let g₀ : mixedStageChord G (mixedStageRoundData a) s := ⟨g.val, by
      obtain ⟨k₀, k₁, ks, kv⟩ := g.property
      refine ⟨k₀, k₁, ks, fun t ht ↦ ?_⟩
      simpa only [hH] using kv t ht⟩
    obtain ⟨ψ, hx, c, hzero, hl, hu, hJ, hInv⟩ := hModels (P.data s) hH s g
    exact ⟨⟨gap s g₀, ⟨hδ, h₃.trans (hgap s g₀).1⟩,
        endSpectralRealization_of_roundEnds G φ a hH (hRound s) g g₀ rfl (hgap s g₀).2⟩,
      ⟨ψ, hx, c, hzero, hl, hu, hJ, fun δ' hδ' ↦ hInv δ' (hδ'.trans_lt h₂)⟩,
      γ, h₄, fun out ↦ hDecay (P.data s) hH hRound s g out⟩
  exact ⟨⟨hchord i, hchord o⟩, fun u ↦ hFred (P.data s) hH hRound s i o u δ hδ h₁⟩

/-- Height-stage part of the action. -/
theorem heightSelectedWeight : HeightSelectedWeight G φ :=
  fun _ ha ↦ heightWeightCap_exists G φ ha

/-- The full stage with disjoint final supports has no chords, for every member. -/
theorem finalStageChordless : FinalStageChordless G φ :=
  fun _ _ _ _ P hd ↦ isEmpty_chords_final P hd

/-- Every weight below a cap is the weight of every member at its height stages and full stage. -/
theorem stageWeight_of_cap {a : D → Vec3} {ε : ℝ} (hcap : HeightWeightCap G φ a ε) {δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) :
    StageWeight G φ P δ :=
  ⟨hδ, fun s hs i o ↦ hcap.2 δ hδ hδε F aL P s hs i o, fun hd ↦ isEmpty_chords_final P hd⟩

/-- The order of choices: axes → cap → local selection at that cap → every member → its weight. -/
theorem selectedWeightOrder : SelectedWeightOrder G φ := by
  intro a ha
  obtain ⟨ε, hcap⟩ := heightWeightCap_exists G φ ha
  refine ⟨ε, hcap, fun {εL} R hsel ↦ ?_⟩
  obtain ⟨rate, hrate, δ, hδ, hδε, F, aL, hR⟩ := hsel ε hcap.1
  exact ⟨rate, hrate, δ, hδ, hδε, F, aL, hR, fun P ↦ stageWeight_of_cap G φ hcap hδ hδε P⟩

/-- The proved content of action `mixed-regularity--selected-weight`: height stages (uniform cap),
full stage (no chords) and the order of choices with the local selection. The base stage in the
native product sense (`BaseStageNativeAdmissible`) is not included. -/
theorem selectedWeight :
    HeightSelectedWeight G φ ∧ FinalStageChordless G φ ∧ SelectedWeightOrder G φ :=
  ⟨heightSelectedWeight G φ, finalStageChordless G φ, selectedWeightOrder G φ⟩

end JainFirst.Unconditional.SelectedWeight
