module

public import JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex
import JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedFrameAudit
import JainFirst.Pairwise.MixedStageRelativeNativeDeterminantAudit
import JainFirst.Pairwise.MixedStageDiscClassDifferenceAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativeRoundNormalForm
import all JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm
import all JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanPhase
import all JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound
import Lean

/-! The exact native round normalization and actual measured same-ended integer, jointly with the published geometric audits. -/

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeProductFormAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeProductFormAt_apply

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeProductFormAt_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeProductFormAt_compatible

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeRoundAt_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeRoundAt_readout

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeEuclideanNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeEuclideanNormalForm

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeReadoutBases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeReadoutBases

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeDegree_eq_of_measuredReadouts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeDegree_eq_of_measuredReadouts

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredIndex_eq_nativeDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredIndex_eq_nativeDegree

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeEndpointPlanes_lagrangian_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeEndpointPlanes_lagrangian_disjoint

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeEndpointPlaneUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeEndpointPlaneUnitary

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeEndpointPlaneGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeEndpointPlaneGap

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualMeasuredIndex_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualMeasuredIndex_eq_native

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeCommonForm_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeCommonForm_eval

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePairedEuclideanNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePairedEuclideanNormalForm

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeRoundNormalForm,
    `JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm,
    `JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanPhase,
    `JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredEnds,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Measured mixed cobordism index audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Measured mixed cobordism index joint audit passed for {names.size} declarations."
