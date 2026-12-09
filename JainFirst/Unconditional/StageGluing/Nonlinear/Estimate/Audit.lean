module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.Main

/-!
# Audit of package N1c (`framedRemainderEstimate_of_fibreLipschitz`)

Every public theorem of `Estimate/SubBall.lean` and `Estimate/Main.lean` uses only the standard
axioms, and the frozen statement `FramedRemainderEstimate` follows from the frozen statement
`FramedFibreLipschitz` with no further hypothesis. Combined with the compiled assembly of
`Interfaces.lean`, the action statement `NonlinearEstimatesProperStage` follows from
`UniformPreglueJets`, `UniformFramedCoefficientSections` and `FramedFibreLipschitz`.
-/

namespace JainFirst.Unconditional.StageGluing.Nonlinear

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.closedBall_subset_region_of_value_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Estimate.closedBall_subset_region_of_value_norm

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.remainder_spatialOffsetSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Estimate.remainder_spatialOffsetSection

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.fderiv_spatialOffsetSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Estimate.fderiv_spatialOffsetSection_zero

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.norm_spatialRemainder_sub_le_of_subBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Estimate.norm_spatialRemainder_sub_le_of_subBall

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.spatialOffsetSection_quadratic_of_subBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Estimate.spatialOffsetSection_quadratic_of_subBall

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.remainderEstimateAt_of_fibreLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remainderEstimateAt_of_fibreLipschitz

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.framedRemainderEstimate_of_fibreLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framedRemainderEstimate_of_fibreLipschitz

/-- The interface statement of package N1c, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hLip : FramedFibreLipschitz G φ) :
    FramedRemainderEstimate G φ :=
  framedRemainderEstimate_of_fibreLipschitz G φ hLip

/-- With the compiled assembly of `Interfaces.lean`: the action from the two construction packages
and the fibre Lipschitz package. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hJets : UniformPreglueJets G φ)
    (hSections : UniformFramedCoefficientSections G φ) (hLip : FramedFibreLipschitz G φ) :
    NonlinearEstimatesProperStage G φ :=
  nonlinearEstimatesProperStage_of_allPackages G φ hJets hSections
    (framedRemainderEstimate_of_fibreLipschitz G φ hLip)

end JainFirst.Unconditional.StageGluing.Nonlinear
