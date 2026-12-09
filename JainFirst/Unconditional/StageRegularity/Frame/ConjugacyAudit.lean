module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Assembly
public import JainFirst.Unconditional.StageRegularity.Frame.RelativeFrameJetIdentity
public import JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred

/-!
# Audit of package T2 (`FrameConjugacy`)

Every public theorem of `Frame/RelativeFrameJetIdentity.lean` and `Frame/ConjugacyCentred.lean`
depends only on the three standard axioms. The examples show that the package statement
`FrameConjugacy` (`Interfaces.lean:343`, unchanged) is proved with no further hypothesis, and that
with it the checked assembly step `surjective_of_mixedStripRegular` gives an onto linearization of
**every** completed physical section (in particular the retained `selectedSection`) of a strip with
a regular witness, without a frame-conjugacy hypothesis.
-/

@[expose] public noncomputable section

open Function

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Pairwise JainFirst.Analysis JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StagePerturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatial_coefficientFirstJet_eq_shiftedPair

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_frameChange_geometricJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_frameChange_geometricJet

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_fderiv_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageOffCentre_fderiv_conjugate

/-- info: 'JainFirst.Unconditional.StageRegularity.frameConjugacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.frameConjugacy

/-- The package statement `FrameConjugacy` holds with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : FrameConjugacy G φ :=
  frameConjugacy G φ

/-- With `frameConjugacy`, a regular witness of a strip of a family datum makes the linearization of
every completed physical section of that strip onto (the assembly step with its `FrameConjugacy`
hypothesis discharged). -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    (fam : HeightStagePerturbation a U) (p : HilbertParameters)
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {i o : mixedStageChord G A s} {u : Strip A i o} {δ : ℝ} (hδ : 0 < δ)
    (r : MixedStripRegular G φ a fam p u δ) (C : CompletedPhysicalSection G φ a u δ) :
    Surjective C.linearization :=
  surjective_of_mixedStripRegular G φ (frameConjugacy G φ) fam p hδ r C

end JainFirst.Unconditional.StageRegularity
