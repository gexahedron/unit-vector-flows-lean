module

public import JainFirst.Unconditional.StageRegularity.Joint.Section
public import JainFirst.Unconditional.StageRegularity.Joint.Partials

/-!
# Audit of package F+J of `mixed-regularity`

Enforced three-axiom guards, one per public theorem of `Joint/Coefficients.lean`,
`Joint/ParameterDerivative.lean`, `Joint/Section.lean` and `Joint/Partials.lean`, and an example
showing that the package statement `JointSectionExists` is proved with no further hypothesis.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialComplex_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialComplex_family

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialPrincipal_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialPrincipal_family

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual_family

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialZerothResidual_eq_of_tangentEndomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialZerothResidual_eq_of_tangentEndomorphism

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialJetAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialJetAt

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialJetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialJetBackground

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialJetBackground_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageCompatibleCoreSpatialJetBackground_open

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialPrincipal_square_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageCompatibleCoreSpatialPrincipal_square_neg

/-- info: 'JainFirst.Unconditional.StageRegularity.fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter

/-- info: 'JainFirst.Unconditional.StageRegularity.fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter_of_hamiltonian

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStage_relativeJointSection_of_jetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStage_relativeJointSection_of_jetBackground

/-- info: 'JainFirst.Unconditional.StageRegularity.jointSectionExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.jointSectionExists

/-- info: 'JainFirst.Unconditional.StageRegularity.fderiv_eq_coprod_of_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.fderiv_eq_coprod_of_partials

/-- Package J: the statement `JointSectionExists` holds with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : JointSectionExists G φ :=
  jointSectionExists G φ

end JainFirst.Unconditional.StageRegularity
