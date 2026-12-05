module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.JointCentres

/-!
# Audit of package JC (agent `ijc`)

Enforced three-axiom guards on the closing theorem `imageJointCentres` and on every public theorem of
`ImageEnd/Centres/`, and an `example` showing that the frozen statement `ImageJointCentres`
(`ImageEnd/Interfaces.lean:264`) is proved with no further hypothesis.
-/

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageJointCentres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.imageJointCentres

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalFrame_chordFlow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalFrame_chordFlow_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.chordFinalFrameTransport_apply_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.chordFinalFrameTransport_apply_of_hamiltonian

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.chordFinalFrameTransport_symm_apply_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.chordFinalFrameTransport_symm_apply_of_hamiltonian

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalFrame_tangentEndomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalFrame_tangentEndomorphism

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.jointStripComplexSmooth_finalFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.jointStripComplexSmooth_finalFrame

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.conjugateCLM_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.conjugateCLM_apply_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalFrame_tangentEndomorphism_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalFrame_tangentEndomorphism_eq_conj

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_hilbertWeightedDerivative_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_hilbertWeightedDerivative_at

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_smoothAmbientAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_smoothAmbientAction

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_hilbertUniversalSurjective_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_hilbertUniversalSurjective_at

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_hilbertJointSection_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_finalFrame_hilbertJointSection_at

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.closure_chordFlowFreeTarget_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.closure_chordFlowFreeTarget_subset

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_endChord_of_finalChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_endChord_of_finalChord

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_endStrip_of_finalStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_endStrip_of_finalStrip

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.isCompact_imageFrozenSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.isCompact_imageFrozenSet

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.chordFlow_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.chordFlow_member

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.imageFinal_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.imageFinal_frozen

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalChord_not_mem_imageFrozenSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.finalChord_not_mem_imageFrozenSet

/-- info: 'JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_imageVisit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.exists_imageVisit

/-- Package JC: the frozen statement `ImageJointCentres` is proved with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] :
    ImageJointCentres G φ edge hR :=
  imageJointCentres G φ edge hR

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
