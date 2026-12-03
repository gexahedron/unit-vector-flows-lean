module

public import JainFirst.Pairwise.MixedStageRelativeCompatibleCoreSectionIndex
import JainFirst.Pairwise.MixedStageRelativeActualRoundIndexAudit
import JainFirst.Pairwise.MixedStageCompatibleCoreFredholmAudit
import all JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate
import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationAudit
import all JainFirst.Pairwise.MixedStageRelativeCompatibleCoreProjectorTail
import all JainFirst.Pairwise.MixedStageRelativeCompatibleCoreEuclidean
import all JainFirst.Pairwise.MixedStageRelativeCompatibleCoreIndex
import all JainFirst.Pairwise.MixedStageRelativeCompatibleCoreSectionIndex
import Lean

/-! The compatible-core signed comparison and its exact original chart together with the old translation consumer. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCore_projection_end_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCore_projection_end_C1

/-- info: 'JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCoreEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCoreEuclidean

/-- info: 'JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCoreIndex_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCoreIndex_eq_native

/-- info: 'JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCoreSectionIndex_eq_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageRelativeCompatibleCoreSectionIndex_eq_disc

/-- info: 'JainFirst.Floer.V4.SphereStripTransport.certifiedTails_of_constantEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.SphereStripTransport.certifiedTails_of_constantEnds

/-- info: 'JainFirst.Floer.V4.StripProductTransport.certifiedTails_of_constantEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.StripProductTransport.certifiedTails_of_constantEnds

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageRelativeCompatibleCoreProjectorTail,
    `JainFirst.Pairwise.MixedStageRelativeCompatibleCoreEuclidean,
    `JainFirst.Pairwise.MixedStageRelativeCompatibleCoreIndex,
    `JainFirst.Pairwise.MixedStageRelativeCompatibleCoreSectionIndex,
    `JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Compatible-core signed index audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Compatible-core actual section signed-index joint audit passed for {names.size} declarations."
