module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Interfaces
public import JainFirst.Unconditional.StageRegularity.Joint.Section
public import JainFirst.Unconditional.StagePerturbation.ConsumerFit
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# Package J': the joint section over an `ActiveHeightFamily` (agent `fja`)

Re-typing of `StageRegularity.jointSectionExists` (`StageRegularity/Joint/Section.lean:284`) from
`HeightStagePerturbation` to `ActiveHeightFamily` (statement `ActiveJointSectionExists`,
`FalseEnd/Interfaces.lean:218`). The general joint section
`exists_mixedStage_relativeJointSection_of_jetBackground` (`Joint/Section.lean:72`, generic in the family) and the
frozen chord neighbourhood `exists_heightStagePerturbation_frozenOpenChords` (`StagePerturbation/ConsumerFit.lean:82`,
which takes only `FrozenCollars`) are reused as they are. Copied with the family type replaced (no field other than
`sameHamiltonian` and `frozen` is used):

* `Centres.chordEquiv` — copy of `heightStagePerturbation_chordEquiv` (`ConsumerFit.lean:62`);
* `Centres.eq_of_mem_frozen` — copy of `HeightStagePerturbation.eq_of_mem_frozen` (`ConsumerFit.lean:101`);
* `activeJointSectionExists : ActiveJointSectionExists G φ` — copy of `jointSectionExists`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.StagePerturbation
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "Pt" => (Dart E → UnitSphere)

/-- Copy of `heightStagePerturbation_chordEquiv`: the unchanged Hamiltonian makes the chords of the reference and of
every datum of the family at every stage equivalent by the identical chord map. -/
def Centres.chordEquiv (G : Graph V E) {a : Dart E → Vec3} {U : Set Pt}
    (fam : ActiveHeightFamily a U) (p : HilbertParameters) (stage : Finset E) :
    mixedStageChord G (mixedStageRoundData a) stage ≃ mixedStageChord G (fam.data p) stage where
  toFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    rw [fam.sameHamiltonian p]
    exact g.property.2.2.2 t ht⟩
  invFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    rw [← fam.sameHamiltonian p]
    exact g.property.2.2.2 t ht⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem Centres.chordEquiv_val (G : Graph V E) {a : Dart E → Vec3} {U : Set Pt}
    (fam : ActiveHeightFamily a U) (p : HilbertParameters) (stage : Finset E)
    (g : mixedStageChord G (mixedStageRoundData a) stage) :
    (Centres.chordEquiv G fam p stage g).val = g.val :=
  rfl

/-- Copy of `HeightStagePerturbation.eq_of_mem_frozen`: off the free target all parameters of the family have the
same structure. -/
theorem Centres.eq_of_mem_frozen {a : Dart E → Vec3} {U : Set Pt}
    (fam : ActiveHeightFamily a U) {N : Set (ℝ × Pt)}
    (hOff : ∀ q ∈ N, q ∉ chordFlowFreeTarget (mixedStageRoundData a) U)
    (p p' : HilbertParameters) (q : ℝ × Pt) (hq : q ∈ N) :
    (fam.data p).complexStructure.tangentEndomorphism q =
      (fam.data p').complexStructure.tangentEndomorphism q :=
  (fam.frozen p q (hOff q hq)).trans (fam.frozen p' q (hOff q hq)).symm

/-- **Package J'.** `ActiveJointSectionExists` holds: copy of `jointSectionExists` (`Joint/Section.lean:284`) with
the family type `ActiveHeightFamily`; the general joint section at the family `fam.data`, whose structures are
jointly smooth (`fam.jointSmooth`), whose data have the literal Hamiltonian of the reference
(`fam.sameHamiltonian`), and which is frozen on one open time–target set containing every chord graph of every
stage (`exists_heightStagePerturbation_frozenOpenChords`, `Centres.eq_of_mem_frozen`); the chords of `fam.data p₀`
are those of the reference (`Centres.chordEquiv`). -/
theorem activeJointSectionExists (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ActiveJointSectionExists G φ := by
  intro a U fam hU p₀ s i o v T δ hδ bg hJet hCompact
  obtain ⟨N, hN, hChords, hOff⟩ := exists_heightStagePerturbation_frozenOpenChords G hU
  have hChord (g : mixedStageChord G (fam.data p₀) s) (t : ChordInterval) :
      ((t : ℝ), g.val t) ∈ N :=
    hChords s ((Centres.chordEquiv G fam p₀ s).symm g) t
  have hEnd (t : ChordInterval) :
      ((t : ℝ), v.map (chordStart, t)) ∈ N ∧ ((t : ℝ), v.map (chordFinish, t)) ∈ N := by
    rw [v.atOutput, v.atInput]
    exact ⟨hChord o t, hChord i t⟩
  exact exists_mixedStage_relativeJointSection_of_jetBackground G φ a fam.data p₀ v T
    fam.jointSmooth (fun p ↦ mixedStageCompatibleCore_chordVectorField a (fam.sameHamiltonian p))
    hN hEnd (fun p q hq ↦ Centres.eq_of_mem_frozen fam hOff p p₀ q hq) δ hδ bg hJet hCompact

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
