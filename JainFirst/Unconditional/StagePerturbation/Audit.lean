module

public import JainFirst.Unconditional.StagePerturbation.Main
public import JainFirst.Unconditional.StagePerturbation.ConsumerFit

/-!
# Axiom audit of action `mixed-regularity--admissible-perturbation-region`

Every public theorem and construction of `Collars.lean`, `Visits.lean`, `Family.lean`, `Main.lean` and
`ConsumerFit.lean` depends only on the standard axioms (enforced by `#guard_msgs`). The `example`s
confirm that each interface statement of `Interfaces.lean` is proved with no further hypothesis.
-/

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_mixedStage_frozenCollars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_mixedStage_frozenCollars

/--
info: 'JainFirst.Unconditional.StagePerturbation.chordFlowFreeTarget_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.chordFlowFreeTarget_eq_reference

/--
info: 'JainFirst.Unconditional.StagePerturbation.requiredVisits_of_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.requiredVisits_of_escape

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_mixedStage_freeRegularRegions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_mixedStage_freeRegularRegions

/--
info: 'JainFirst.Unconditional.StagePerturbation.memberVisits_of_freeRegularRegions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.memberVisits_of_freeRegularRegions

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_memberVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_memberVisits

/--
info: 'JainFirst.Unconditional.StagePerturbation.stripData_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.stripData_eq_of

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation

/--
info: 'JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.chordFlow_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.chordFlow_data

/--
info: 'JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.boundary_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.boundary_round

/--
info: 'JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.round_of_mem_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.round_of_mem_collar

/--
info: 'JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.coefficient_eq_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.coefficient_eq_zero_of_not_mem

/--
info: 'JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.data_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.data_zero

/--
info: 'JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.ends_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.ends_round

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedData_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedData_height

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedData_not_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedData_not_height

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedData_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedData_empty

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedData_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedData_hamiltonian

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedData_boundary_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedData_boundary_round

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedData_ends_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedData_ends_round

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedMember' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedMember

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedMember_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedMember_data

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedMember_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedMember_height

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedMember_not_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedMember_not_height

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedMember_zero_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedMember_zero_height

/--
info: 'JainFirst.Unconditional.StagePerturbation.ordinaryStageFamily_eq_of_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.ordinaryStageFamily_eq_of_data

/--
info: 'JainFirst.Unconditional.StagePerturbation.perturbedMember_zero_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.perturbedMember_zero_witness

/--
info: 'JainFirst.Unconditional.StagePerturbation.familyMembers_of_visits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.familyMembers_of_visits

/--
info: 'JainFirst.Unconditional.StagePerturbation.admissiblePerturbationRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.admissiblePerturbationRegion

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_members' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_members

/--
info: 'JainFirst.Unconditional.StagePerturbation.heightStagePerturbation_chordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.heightStagePerturbation_chordEquiv

/--
info: 'JainFirst.Unconditional.StagePerturbation.heightStagePerturbation_chordEquiv_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.heightStagePerturbation_chordEquiv_val

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_frozenOpenChords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_frozenOpenChords

/--
info: 'JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.eq_of_mem_frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.HeightStagePerturbation.eq_of_mem_frozen

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_cutoffWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_cutoffWindow

/--
info: 'JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StagePerturbation.exists_heightStagePerturbation_fredholm
/-! ## The interface statements hold with no further hypothesis -/

namespace JainFirst.Unconditional.StagePerturbation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis

/-- The action. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : AdmissiblePerturbationRegion G φ :=
  admissiblePerturbationRegion G φ

/-- Collars and visits for every member of the class. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) (ha : GenericHeightAxes G φ a) :
    ∃ U : Set (Dart E → UnitSphere), FrozenCollars G a U ∧ MemberVisits G φ a U :=
  exists_memberVisits G φ ha

/-- The family exists for every closed collar. -/
example {E : Type} [Fintype E] (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere))
    (hU : IsClosed U) : Nonempty (HeightStagePerturbation a U) :=
  exists_heightStagePerturbation a hU

/-- Every family member is round at the two boundary times (original coordinates). -/
example {E : Type} [Fintype E] (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere))
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) (x : Dart E → UnitSphere) :
    (fam.data p).complexStructure.tangentEndomorphism (0, x) =
        (potentialProductStructure (Dart E)).toEndomorphism x ∧
      (fam.data p).complexStructure.tangentEndomorphism (1, x) =
        (potentialProductStructure (Dart E)).toEndomorphism x :=
  ⟨fam.boundary_round p (Or.inl rfl) x, fam.boundary_round p (Or.inr rfl) x⟩

/-- Every family member is round near the chord graphs of every stage (original coordinates). -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere)) (hU : FrozenCollars G a U)
    (fam : HeightStagePerturbation a U) (p : HilbertParameters) (stage : Finset E) :
    MixedStageCompatibleCoreRoundEnds G (fam.data p) stage :=
  fam.ends_round G hU.2 p stage

/-- The base stage and the full stage with disjoint final supports are untouched. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (U : Set (Dart E → UnitSphere)) (hU : FrozenCollars G a U)
    (fam : HeightStagePerturbation a U) (P : OrdinaryStageFamily G φ a F aL)
    (p : HilbertParameters) :
    (perturbedMember P fam hU p).data ∅ = P.data ∅ ∧
      (FinalDisjoint G → (perturbedMember P fam hU p).data Finset.univ = P.data Finset.univ) :=
  ⟨perturbedMember_not_height P fam hU p fun h ↦ h.1 rfl,
    fun hfin ↦ perturbedMember_not_height P fam hU p fun h ↦ h.2 ⟨rfl, hfin⟩⟩

/-- The parameter `0` gives the explicit round member of node `ordinary-stage-data`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hE : Nonempty E) (ha : GenericHeightAxes G φ a) (hε : 0 < ε) (hπ : ε < Real.pi)
    (U : Set (Dart E → UnitSphere)) (hU : FrozenCollars G a U)
    (fam : HeightStagePerturbation a U) :
    perturbedMember (ordinaryStageWitness G φ a F aL hE ha hε hπ) fam hU 0 =
      ordinaryStageWitness G φ a F aL hE ha hε hπ :=
  perturbedMember_zero_witness G φ hE ha hε hπ fam hU

end JainFirst.Unconditional.StagePerturbation
