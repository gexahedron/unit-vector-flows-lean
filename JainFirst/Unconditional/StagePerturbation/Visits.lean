module

public import JainFirst.Unconditional.StagePerturbation.Collars
public import JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints
public import JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.PairExistence.ChordFlowRegularPoints
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.Strip

/-!
# The required visits of the height stages

Manuscript tex 2632–2668 (proof of `lem:vertex`, ordinary part of the injective-point argument): for a
nonstationary strip the time-slice-injective regular points form an open dense set, and since the strip
leaves `𝒦` such a point can be chosen with its value outside `𝒦`.

From the escape (`exists_mixedStage_frozenCollars`) the general
`exists_chordFlowStraightened_freeRegularRegion` (open dense regular time-slice-injective points of
the straightened strip) gives an open nonempty region outside the collar, and the general
`chordFlow_physical_freeRegion` transports it to the original time–target coordinates, where it lies
in the free target `chordFlowFreeTarget`. The injective-point theorem is not re-proved.

The visits hold for every datum with the reference Hamiltonian and round neighbourhoods of the chord
graphs of every stage, in particular for every height stage of every member of the class
(`exists_memberVisits`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StagePerturbation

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
local notation "Pt" => (D → UnitSphere)
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

omit [Fintype V] [DecidableEq E] in
/-- A datum with the reference Hamiltonian has the same free target: the free target is defined by
the chord flow, which only depends on the Hamiltonian. -/
theorem chordFlowFreeTarget_eq_reference (a : D → Vec3) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) (U : Set Pt) :
    chordFlowFreeTarget A U = chordFlowFreeTarget (mixedStageRoundData a) U := by
  unfold chordFlowFreeTarget
  rw [mixedStageCompatibleCore_chordFlow_eq a hH]

/-- The required visits of one stage from the escape of its nonstationary strips from a closed
collar. -/
theorem requiredVisits_of_escape (a : D → Vec3) {U : Set Pt} (hU : IsClosed U) {A : StripData σ}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) (s : Finset E)
    (hEscape : ∀ (input output : mixedStageChord G A s) (u : Strip A input output),
      u.Nonstationary → ∃ z ∈ Floer.openStrip, (v u) z ∉ U) :
    RequiredVisits G a U A s := by
  intro input output u hu
  obtain ⟨W, hW, hWne, hPts⟩ :=
    exists_chordFlowStraightened_freeRegularRegion D u hu hU (hEscape input output u hu)
  refine ⟨W, hW, hWne, ?_⟩
  have hh := chordFlow_physical_freeRegion A hω u hPts
  rwa [chordFlowFreeTarget_eq_reference a hH U] at hh

/-- **Free regular regions.** For generic axes there is one closed collar of all chord starts of all
stages such that every datum with the reference Hamiltonian and round neighbourhoods of the chord
graphs of every stage has the required visits at every stage. -/
theorem exists_mixedStage_freeRegularRegions {a : D → Vec3} (ha : GenericHeightAxes G φ a) :
    ∃ U : Set Pt, FrozenCollars G a U ∧
      ∀ (A : StripData σ), A.hamiltonian = (mixedStageRoundData a).hamiltonian →
        (∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage) →
        ∀ s : Finset E, RequiredVisits G a U A s := by
  obtain ⟨U, hU, hEscape⟩ := exists_mixedStage_frozenCollars G φ ha
  exact ⟨U, hU, fun A hH hRound s ↦
    requiredVisits_of_escape G a hU.1 hH s (hEscape A hH hRound s)⟩

/-- The visits of every member of the class at every height stage, from the visits of the data with
the reference Hamiltonian and round ends (fields `height` and `ends_round` of the member). -/
theorem memberVisits_of_freeRegularRegions {a : D → Vec3} {U : Set Pt}
    (hV : ∀ (A : StripData σ), A.hamiltonian = (mixedStageRoundData a).hamiltonian →
      (∀ stage : Finset E, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∀ s : Finset E, RequiredVisits G a U A s) :
    MemberVisits G φ a U :=
  fun _ _ Q s hs ↦ hV (Q.data s) (Q.height s hs) (Q.ends_round s hs) s

/-- For generic axes there is one closed collar of all chord starts such that every height stage of
every member of the class has the required visits. -/
theorem exists_memberVisits {a : D → Vec3} (ha : GenericHeightAxes G φ a) :
    ∃ U : Set Pt, FrozenCollars G a U ∧ MemberVisits G φ a U := by
  obtain ⟨U, hU, hV⟩ := exists_mixedStage_freeRegularRegions G φ ha
  exact ⟨U, hU, memberVisits_of_freeRegularRegions G φ hV⟩

end JainFirst.Unconditional.StagePerturbation
