module

public import JainFirst.Pairwise.HamiltonianImageContinuationTrineParameterSection
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedSectionAudit

/-! Guarded audit for the full jointly nonlinear actual finite continuation family. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineContinuationWeightedColumn_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineContinuationWeightedColumn_ae

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineContinuation_nativeParameterSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineContinuation_nativeParameterSection
