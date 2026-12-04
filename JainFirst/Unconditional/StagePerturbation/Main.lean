module

public import JainFirst.Unconditional.StagePerturbation.Family

/-!
# Action `mixed-regularity--admissible-perturbation-region`

For generic axes `a`: the collar `U` of all chord starts of all stages and the escape
(`Collars.lean`), the required visits for every member of the class (`Visits.lean`), the Hilbert
family with the free target of `U` and, for every member `P` of the class and every parameter, the
member `perturbedMember P fam hU p` of the class (`Family.lean`). Collars and family depend on the axes
only.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StagePerturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The family lands in the class for every member `P`: the members `perturbedMember P fam hU p`. -/
theorem familyMembers_of_visits {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    (hU : FrozenCollars G a U)
    (hV : ∀ (A : StripData (sphereProductForm (Dart E))),
      A.hamiltonian = (mixedStageRoundData a).hamiltonian →
      (∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∀ s : Finset E, RequiredVisits G a U A s)
    (fam : HeightStagePerturbation a U) : FamilyMembers G φ a U fam := by
  intro ε F aL P
  refine ⟨perturbedMember P fam hU, fun p s hs ↦ perturbedMember_height P fam hU p hs,
    fun p s hs ↦ perturbedMember_not_height P fam hU p hs,
    fun s hs ↦ perturbedMember_zero_height P fam hU hs, fun p s hs ↦ ?_⟩
  exact hV _ ((perturbedMember P fam hU p).height s hs) ((perturbedMember P fam hU p).ends_round s hs) s

/-- **Action `mixed-regularity--admissible-perturbation-region`.** -/
theorem admissiblePerturbationRegion : AdmissiblePerturbationRegion G φ := by
  intro a ha
  obtain ⟨U, hU, hV⟩ := exists_mixedStage_freeRegularRegions G φ ha
  obtain ⟨fam⟩ := exists_heightStagePerturbation a hU.1
  exact ⟨U, hU, memberVisits_of_freeRegularRegions G φ hV, fam,
    familyMembers_of_visits G φ hU hV fam⟩

/-- The explicit form of the action, for the consumer: the collar, the family and the explicit
members `perturbedMember P fam hU p`, with their stage data, their visits and the parameter `0`. -/
theorem exists_heightStagePerturbation_members {a : Dart E → Vec3} (ha : GenericHeightAxes G φ a) :
    ∃ (U : Set (Dart E → UnitSphere)) (hU : FrozenCollars G a U) (fam : HeightStagePerturbation a U),
      MemberVisits G φ a U ∧
      ∀ {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
        (P : OrdinaryStageFamily G φ a F aL) (p : HilbertParameters),
        (perturbedMember P fam hU p).data = perturbedData P fam p ∧
          (∀ s : Finset E, HeightStage G s → (perturbedMember P fam hU p).data s = fam.data p) ∧
          (∀ s : Finset E, ¬ HeightStage G s → (perturbedMember P fam hU p).data s = P.data s) ∧
          ∀ s : Finset E, HeightStage G s →
            RequiredVisits G a U ((perturbedMember P fam hU p).data s) s := by
  obtain ⟨U, hU, hV⟩ := exists_mixedStage_freeRegularRegions G φ ha
  obtain ⟨fam⟩ := exists_heightStagePerturbation a hU.1
  have hM : MemberVisits G φ a U := memberVisits_of_freeRegularRegions G φ hV
  refine ⟨U, hU, fam, hM, fun F aL P p ↦ ⟨perturbedMember_data P fam hU p,
    fun s hs ↦ perturbedMember_height P fam hU p hs,
    fun s hs ↦ perturbedMember_not_height P fam hU p hs,
    fun s hs ↦ hM F aL (perturbedMember P fam hU p) s hs⟩⟩

end JainFirst.Unconditional.StagePerturbation
