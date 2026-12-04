module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Assembly
public import JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred
public import JainFirst.Unconditional.StageRegularity.Residual.Carrier
public import JainFirst.Unconditional.StageRegularity.Residual.FixedSlice
public import JainFirst.Unconditional.StageRegularity.Residual.Stratum

/-!
# Audit of package R (residual selection)

Every public theorem of `Residual/*.lean` depends only on the three standard axioms, the package
statement `ResidualRegular G φ` of `Interfaces.lean:405` is proved with no hypothesis beyond the
graph data, and it fits the checked assembly `mixedRegularity_of_packages` (`Assembly.lean:78`)
together with the proved `frameConjugacy`, leaving only `JointCentersExist` (package C).
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

set_option autoImplicit false

/-- info: 'JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageChordAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.contDiffOn_mixedStageChordAmbient

/-- info: 'JainFirst.Unconditional.StageRegularity.stripEndDecay_mono_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.stripEndDecay_mono_rate

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStagePhysicalWeightedCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStagePhysicalWeightedCarrier

/-- info: 'JainFirst.Unconditional.StageRegularity.MixedJointCenter.fderiv_fixedSpatial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.MixedJointCenter.fderiv_fixedSpatial

/-- info: 'JainFirst.Unconditional.StageRegularity.residual_mixedStage_regularChordStratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.residual_mixedStage_regularChordStratum

/-- info: 'JainFirst.Unconditional.StageRegularity.residualRegular_of_weightedReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.residualRegular_of_weightedReadout

/-- info: 'JainFirst.Unconditional.StageRegularity.residualRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.residualRegular

/-- Package R: the statement `ResidualRegular` holds with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ResidualRegular G φ :=
  residualRegular G φ

/-- The plan's form: the weighted readout implies `ResidualRegular`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : WeightedReadout G φ → ResidualRegular G φ :=
  residualRegular_of_weightedReadout G φ

/-- Fit with the checked assembly: with `residualRegular` and `frameConjugacy` the action follows
from `JointCentersExist` alone. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hC : JointCentersExist G φ) : MixedRegularity G φ :=
  mixedRegularity_of_packages G φ hC (residualRegular G φ) (frameConjugacy G φ)

end JainFirst.Unconditional.StageRegularity
