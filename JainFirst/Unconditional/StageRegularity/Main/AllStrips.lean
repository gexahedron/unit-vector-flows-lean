module

public import JainFirst.Unconditional.StageRegularity.Main.Action
public import JainFirst.Unconditional.StageRegularity.Stationary.Main

/-!
# The action `mixed-regularity` for every strip of every stage `s ≠ ∅`

`mixedRegularity` (the residual selection) treats the nonstationary strips; the stationary strips are
regular for every member (`stationaryRetainedRegular`). Together: for generic axes, every local
packet, every weight of all members and every member `P₀` there is a member `P`, equal to `P₀` off the
height stages, such that the linearization of the retained section of **every** strip (stationary or
not, any index) of every stage `s ≠ ∅` of `P` is onto. Nothing is stated for the base stage `∅`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StagePerturbation
open JainFirst.Unconditional.SelectedEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- Regularity of all retained sections of the member `P` at the weight `δ`: for every stage `s ≠ ∅`,
every chord pair and **every** strip `u` of `P(s)` (stationary or not, no index restriction), the
linearization of the retained completed physical section `selectedSection G φ P hw hs u` is onto. -/
def AllStripsRegular {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) : Prop :=
  ∀ (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) i o), Surjective (selectedSection G φ P hw hs u).linearization

/-- **Action `mixed-regularity`, every strip.** For generic axes `a`, every local packet `(F, aL)`,
every weight `δ` that is a weight of every member of the class and every member `P₀`, there is a
member `P` of the same class, equal to `P₀` at the stages that are not height stages, all of whose
retained sections at the stages `s ≠ ∅` have onto linearization. -/
def MixedRegularityAll {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ a : Dart E → Vec3, GenericHeightAxes G φ a →
    ∀ {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
      (δ : ℝ), (∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ) →
      ∀ P₀ : OrdinaryStageFamily G φ a F aL,
        ∃ P : OrdinaryStageFamily G φ a F aL,
          (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
          ∀ hw : StageWeight G φ P δ, AllStripsRegular G φ P hw

/-- The same along the order of choices of `SelectedWeightOrder`: axes, cap, local selection at the
cap (weight below the cap, packet, the selector's whole conclusion `R`), then the member. -/
def MixedRegularityAllOrder {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ a : Dart E → Vec3, GenericHeightAxes G φ a → ∃ ε : ℝ, HeightWeightCap G φ a ε ∧
    ∀ {εL : ℝ} (R : ℝ → ℝ → TrineAmbient.TrineKleinHilbertHeightFamily εL →
        HilbertParameters → Prop),
      (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
          R rate δ F aL) →
      ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < ε ∧
        ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
          R rate δ F aL ∧ (∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ) ∧
          ∀ P₀ : OrdinaryStageFamily G φ a F aL,
            ∃ P : OrdinaryStageFamily G φ a F aL,
              (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
              ∀ hw : StageWeight G φ P δ, AllStripsRegular G φ P hw

/-- The member selected by `mixedRegularity` is regular at every strip, by the stationary clause. -/
theorem mixedRegularityAll {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularityAll G φ := by
  intro a ha εL F aL δ hW P₀
  obtain ⟨P, hP, hreg⟩ := mixedRegularity G φ a ha F aL δ hW P₀
  exact ⟨P, hP, fun hw s hs i o u ↦
    surjective_selectedSection_of_retainedRegular G φ P hw (hreg hw) s hs i o u⟩

/-- The action for every strip, in the order of choices. -/
theorem mixedRegularityAllOrder {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularityAllOrder G φ := by
  intro a ha
  obtain ⟨ε, hcap, hsel⟩ := selectedWeightOrder G φ a ha
  refine ⟨ε, hcap, fun {εL} R hR ↦ ?_⟩
  obtain ⟨rate, hrate, δ, hδ, hδε, F, aL, hRF, hW⟩ := hsel R hR
  exact ⟨rate, hrate, δ, hδ, hδε, F, aL, hRF, hW,
    fun P₀ ↦ mixedRegularityAll G φ a ha F aL δ hW P₀⟩

end JainFirst.Unconditional.StageRegularity
