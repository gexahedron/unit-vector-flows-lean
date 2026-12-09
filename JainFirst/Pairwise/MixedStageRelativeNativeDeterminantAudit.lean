module

public import JainFirst.Pairwise.MixedStageRelativeClosedClassIndex
public import JainFirst.Pairwise.MixedStageCobordismRelativeAmbientContinuity
public import JainFirst.Pairwise.MixedStageCobordismRelativeFrameReadout
public import JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
public import JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
public import JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection
public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov
public import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum
import all JainFirst.Pairwise.MixedStageRelativeClosedClassIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeAmbientContinuity
import all JainFirst.Pairwise.MixedStageCobordismRelativeFrameReadout
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore
import all JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors
import all JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov
import all JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum
import Lean

/-! Audit the full fixed-boundary determinant geometry and the proper-stage index readback. -/

/-- info: 'JainFirst.Pairwise.mixedStageRelativeEuclidean_index_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageRelativeEuclidean_index_eq_native

/-- info: 'JainFirst.Pairwise.continuous_mixedStageCobordismRelativeAmbientFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.continuous_mixedStageCobordismRelativeAmbientFrame

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeFrame_eq_of_matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeFrame_eq_of_matrix_eq

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeFrame_map_actualTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeFrame_map_actualTangent

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeUpperDeterminantSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeUpperDeterminantSection

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeCompactTangent_isRealForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeCompactTangent_isRealForm

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeLowerDeterminantSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeLowerDeterminantSection

/-- info: 'JainFirst.Pairwise.MixedStageCobordismRelativeSections.maslov_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.MixedStageCobordismRelativeSections.maslov_disc

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeNativeSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeNativeSections

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeSphereProduct_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeSphereProduct_simplyConnected

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeDiscMaslovSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeDiscMaslovSum

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageRelativeClosedClassIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeAmbientContinuity,
    `JainFirst.Pairwise.MixedStageCobordismRelativeFrameReadout,
    `JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore,
    `JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors,
    `JainFirst.Pairwise.MixedStageCobordismRelativeLowerSection,
    `JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore,
    `JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov,
    `JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Native determinant audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native determinant and relative index axiom audit passed for {names.size} declarations."
