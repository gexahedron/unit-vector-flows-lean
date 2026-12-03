module

public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout
import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndexAudit
import JainFirst.Pairwise.MixedStageRelativeActualRoundIndexAudit
import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalPrincipalAudit
import JainFirst.Pairwise.CobordismFixedBoundaryNativeIndexComparisonAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjection
import all JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjectionActual
import all JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredTraceLagrangian
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout
import all JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection
import Lean

/-! The exact native zero-H section and measured-model attachment, jointly with the earlier signed loop and proper-stage native audits. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeMeasuredProjectionTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeMeasuredProjectionTail

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualMeasuredProjectionTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualMeasuredProjectionTail

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredForm_eq_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredForm_eq_transport

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredEmbeddingPlane_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredEmbeddingPlane_isLagrangian

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredTracePlanes_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeMeasuredTracePlanes_isLagrangian

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualMeasuredModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualMeasuredModel

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualEndFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualEndFrame

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeNativeRoundSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeNativeRoundSection

/-- info: 'JainFirst.Pairwise.exists_cobordismFixedBoundary_actualNative_index_eq_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_cobordismFixedBoundary_actualNative_index_eq_constant

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjection,
    `JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjectionActual,
    `JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredTraceLagrangian,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredModel,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout,
    `JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSection]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual native mixed cobordism weighted reference audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual native mixed cobordism weighted reference joint audit passed for {names.size} declarations."
