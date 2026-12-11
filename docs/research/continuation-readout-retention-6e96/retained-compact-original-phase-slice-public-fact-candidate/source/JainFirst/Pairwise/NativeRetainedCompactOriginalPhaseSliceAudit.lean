module

public import JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator
public import JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit
public import JainFirst.Pairwise.NativeRetainedCompactTranslationKernel
public import JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery
public import JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase
public import JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex
public import JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex
public import JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase
public import JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase
public import JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice
import all JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator
import all JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit
import all JainFirst.Pairwise.NativeRetainedCompactTranslationKernel
import all JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery
import all JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase
import all JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex
import all JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex
import all JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase
import all JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase
import all JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice
import Lean

/-!
# Actual-origin audit of the retained compact original-phase slice chain

Ten frozen implementation owners contain thirty-seven public contracts
(thirty-one theorems and six definitions), thirty-two private contracts
(fourteen theorems and eighteen definitions), and twenty-four full definition
bodies. The twenty-six named local instances comprise ten public Fact theorem
heads and sixteen private NormedSpace definition heads. Each existing numerical
Fact theorem has public local visibility for public-header elaboration; its type
and proof are unchanged. Thirty-two proof-local class bindings and one local
attribute on the imported assemblyJetProper instance are recorded separately.
Every generated declaration is covered by actual compiler origin; no generated
name or count is predicted.

Relative to the preceding eleven-root source checkpoint, only the ten numerical
Fact visibility modifiers change in the implementation owners. The original
mathematical contracts and proof bodies remain unchanged. The three phase owners
retain the fixed original paper phase, prove its normalization on the same
physical translation, and append the exact endpoint phase-kernel equivalence and
right inverse to the same full retained packet. Both signs keep original C/x,
weight, full branes, initial companion P, literal T.spliced.Tu, prescribed frame,
completed operator and translation. The returned norm bound uses the actual
slice inverse. No current-neck patched-column formula, family-uniform bound or
whole-gluing splice estimate is asserted.

The phase prerequisite has a separately disclosed prospective two-site literal
stripMap refinement. Its public contracts and bodies are unchanged. All source
ancestors and this expanded eleven-root contribution remain compiler-pending.

This research-only expansion preserves the accepted Moving5 verification core
through the frozen eight-root source checkpoint. Its record prefix is reconciled
with every parser tag. Independent written headers, all definition bodies and
source context are retained for full emitted-contract review; actual declaration
types are not used as their own expected mathematical contracts. Missing records,
wrong origins, unsafe or partial declarations, open expressions and nonstandard
recursive axioms remain rejected.

No raw original audit, full job, index, inherited inventory, checker stdout or
archive is approved for Git publication. Fresh source/producer receipts and
independent full actual-contract review remain separate acceptance requirements.
-/


open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, `JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit, `JainFirst.Pairwise.NativeRetainedCompactTranslationKernel, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, `JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase, `JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointFactFour, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedTranslationFactFour, `JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedKernelFactFour, `JainFirst.Pairwise.NativeRetainedCompactTranslationKernel, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedZeroFactFour, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedAuxiliaryPhaseFactFour, `JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedIsolatedIndexFactFour, `JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexFactFour, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.originalPrescribedPhaseFactFour, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseFactFour, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceFactFour, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOperatorAt, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_operator, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_operator, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.FixedSphereProductReadoutGeometry.exists_actualLongitudinalDecay, `JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.FixedSphereProductReadoutGeometry.exists_weightedPhysicalTranslation, `JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.FixedSphereProductReadoutGeometry.actualLongitudinal_kernel_eq_zero, `JainFirst.Pairwise.NativeRetainedCompactTranslationKernel, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_actualWeightedTranslationKernel, `JainFirst.Pairwise.NativeRetainedCompactTranslationKernel, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completedZero_regular_at_autonomous, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completedZero_finiteEnergy_at_autonomous, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_native_of_completedZero_at_autonomous, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.SpatialStripTube.exists_sameTube_auxiliaryPhysicalPhase, `JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_actualKernel_auxiliaryPhysicalPhase, `JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.index_one_of_isolated_autonomous, `JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousIndexAt, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_index, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_index, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.hasDerivAt_originalPhysicalTranslate, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.prescribedEndpointComparison, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.prescribedTranslation_normalized, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.prescribedEndpointComparison, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.prescribedTranslation_normalized, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOriginalPhaseAt, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhase, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhase, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOriginalPhaseSliceAt, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.NegativeCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhaseSlice, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.PositiveCompactFrames.exists_selectedCompact_prescribedEndpoint_originalPhaseSlice, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "theorem")]
  let contractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOperatorAt, `JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousIndexAt, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.prescribedEndpointComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.prescribedEndpointComparison, `JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOriginalPhaseAt, `JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOriginalPhaseSliceAt]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetFibreNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointStateNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedTransport_cast, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.retainedPrescribedOperator_of_target, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedKernelStateNormedSpace, `JainFirst.Pairwise.NativeRetainedCompactTranslationKernel, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedZeroStateNormedSpace, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_background_smooth, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_autonomousGeometry, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_physicalReadout, `JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedAuxiliaryPhaseStateNormedSpace, `JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedIsolatedIndexStateNormedSpace, `JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_phase_zero_shift_neighborhood, `JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetFibreNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexStateNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedPhysicalTranslation_cast, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.retainedPrescribedIndex_of_operator, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.originalFunctional_of_physicalReadback, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationAmbient_injective, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.prescribed_matrix_at_point, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_prescribed_ambient_comparison, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_prescribed_translation_readback, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_prescribed_ambient_comparison, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_prescribed_translation_readback, `JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetFibreNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseStateNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetFibreNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceStateNormedSpace, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.exists_inverse_on_originalPhase, `JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice, "theorem")]
  let privateContractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedKernelStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedZeroStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_autonomousGeometry, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_physicalReadout, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedAuxiliaryPhaseStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedIsolatedIndexStateNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexStateNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseStateNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceStateNormedSpace]
  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[]
  unless owners.size == 10 && required.size == 37 && contractDefinitions.size == 6 &&
      requiredPrivate.size == 32 && privateContractDefinitions.size == 18 &&
      structureContracts.size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 31 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 6 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 14 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "definition")).size == 18 do
    throwError "Retained compact original-phase slice source inventory changed"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let checkClosed : Name → String → Expr → CommandElabM Unit := fun name part e ↦ do
    if e.hasMVar || e.hasFVar || e.hasLooseBVars then
      throwError m!"Open retained-compact-original-phase-slice {part}: {name}"
  let renderExpr : Name → String → Expr → CommandElabM String := fun name part e ↦ do
    checkClosed name part e
    let rendered ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (1000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr e).pretty (width := 1000000)
    if rendered.contains '⋯' || rendered.contains '…' then
      throwError m!"Incomplete retained-compact-original-phase-slice {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete retained-compact-original-phase-slice {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Retained-compact-original-phase-slice contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Retained-compact-original-phase-slice contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Retained-compact-original-phase-slice contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Retained-compact-original-phase-slice contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Retained-compact-original-phase-slice contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Retained-compact-original-phase-slice contract is not a public head: {name}"
    checkClosed name "type" info.type
    return info
  let emitType : String → Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun tag name owner info extra ↦ do
    let renderedType ← renderExpr name "type" info.type
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType)] ++ extra)
    logInfo m!"RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Retained-compact-original-phase-slice body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate retained-compact-original-phase-slice implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained-compact-original-phase-slice implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained-compact-original-phase-slice owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained-compact-original-phase-slice owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Retained-compact-original-phase-slice owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the ten-owner retained compact original-phase slice audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Retained-compact-original-phase-slice public body contract is absent from inventory: {contractName}"
  for contractName in privateContractDefinitions do
    unless requiredPrivate.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Retained-compact-original-phase-slice private body contract is absent from inventory: {contractName}"

  -- One pass over all imported constants, grouped by the compiler's origin.
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets

  let mut seenRequired : Array Name := #[]
  let mut printedPublicBodies : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate retained-compact-original-phase-slice required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated retained-compact-original-phase-slice public body inventory"

  let mut seenStructures : Array Name := #[]
  let mut structuralNames : Array Name := #[]
  let mut constructorCount := 0
  let mut directFieldCount := 0
  for (structureName, owner, expectedFields, expectedParents) in structureContracts do
    if seenStructures.contains structureName then
      throwError m!"Duplicate retained-compact-original-phase-slice structure contract: {structureName}"
    seenStructures := seenStructures.push structureName
    unless required.any (fun row ↦ row.1 == structureName && row.2.1 == owner && row.2.2 == "inductive") do
      throwError m!"Retained-compact-original-phase-slice structure is absent from public inventory: {structureName}"
    let some structureInfo := getStructureInfo? fullEnv structureName
      | throwError m!"Retained-compact-original-phase-slice inductive lacks registered structure metadata: {structureName}"
    unless structureInfo.structName == structureName && structureInfo.fieldNames == expectedFields &&
        structureInfo.fieldInfo.size == expectedFields.size do
      throwError m!"Retained-compact-original-phase-slice direct structure fields changed: {structureName}"
    unless structureInfo.parentInfo.map (fun p ↦ p.structName) == expectedParents do
      throwError m!"Retained-compact-original-phase-slice structure parents changed: {structureName}"
    let structureConstant ← checkedInfo structureName owner "inductive" true
    let .inductInfo inductiveValue := structureConstant
      | throwError m!"Retained-compact-original-phase-slice structure is not an inductive: {structureName}"
    let constructorName := structureName ++ `mk
    unless inductiveValue.ctors == [constructorName] do
      throwError m!"Retained-compact-original-phase-slice structure constructor inventory changed: {structureName}"
    let constructorConstant ← checkedInfo constructorName owner "constructor" true
    let .ctorInfo ctorValue := constructorConstant
      | throwError m!"Retained-compact-original-phase-slice constructor has the wrong kind: {constructorName}"
    unless ctorValue.induct == structureName && ctorValue.numFields == expectedFields.size do
      throwError m!"Retained-compact-original-phase-slice constructor belongs to a different structure or field inventory: {constructorName}"
    if structuralNames.contains constructorName then
      throwError m!"Retained-compact-original-phase-slice structural declaration counted twice: {constructorName}"
    structuralNames := structuralNames.push constructorName
    constructorCount := constructorCount + 1
    emitType "STRUCTURE_CTOR" constructorName owner constructorConstant [
      ("structure", toJson structureName.toString),
      ("parameter_count", toJson ctorValue.numParams),
      ("field_count", toJson ctorValue.numFields)]
    let mut parentRows : Array Json := #[]
    for parent in structureInfo.parentInfo do
      unless parent.subobject do
        throwError m!"Retained-compact-original-phase-slice expected an embedded structure parent: {structureName}"
      unless structureInfo.fieldInfo.any (fun field ↦
          field.projFn == parent.projFn && field.subobject? == some parent.structName) do
        throwError m!"Retained-compact-original-phase-slice parent does not match a direct subobject field: {structureName}"
      parentRows := parentRows.push (Json.mkObj [
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("subobject", toJson parent.subobject)])
    for fieldName in structureInfo.fieldNames do
      let some field := getFieldInfo? fullEnv structureName fieldName
        | throwError m!"Missing retained-compact-original-phase-slice direct field metadata: {structureName}.{fieldName}"
      unless field.projFn == structureName ++ fieldName do
        throwError m!"Retained-compact-original-phase-slice direct projection name changed: {structureName}.{fieldName}"
      if let some parentName := field.subobject? then
        unless expectedParents.contains parentName do
          throwError m!"Retained-compact-original-phase-slice unexpected embedded parent field: {field.projFn}"
      let fieldConstant ← checkedInfo field.projFn owner "definition" true
      if structuralNames.contains field.projFn then
        throwError m!"Retained-compact-original-phase-slice structural declaration counted twice: {field.projFn}"
      structuralNames := structuralNames.push field.projFn
      directFieldCount := directFieldCount + 1
      emitType "STRUCTURE_FIELD" field.projFn owner fieldConstant [
        ("structure", toJson structureName.toString),
        ("field", toJson fieldName.toString),
        ("subobject", toJson (field.subobject?.map Name.toString))]
    let structureRow := Json.mkObj [
      ("name", toJson structureName.toString),
      ("module", toJson owner.toString),
      ("constructor", toJson constructorName.toString),
      ("direct_fields", toJson (structureInfo.fieldNames.map Name.toString)),
      ("flattened_fields_with_subobjects", toJson
        ((getStructureFieldsFlattened fullEnv structureName true).map Name.toString)),
      ("parents", toJson parentRows)]
    logInfo m!"RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_STRUCTURE {structureRow.compress}"
  unless constructorCount == 0 && directFieldCount == 0 && structuralNames.size == 0 do
    throwError "Retained-compact-original-phase-slice structure constructor/field totals changed"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  let mut printedPrivateBodies : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  -- Fourteen private theorem contracts and eighteen private definition contracts are resolved;
  -- every other actual origin is still checked exhaustively.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate retained-compact-original-phase-slice private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Retained-compact-original-phase-slice private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous retained-compact-original-phase-slice private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Retained-compact-original-phase-slice private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
    if privateContractDefinitions.contains userName then
      emitBody name owner info [("user_name", toJson userName.toString)]
      printedPrivateBodies := printedPrivateBodies.push name
  unless printedPrivateBodies.size == privateContractDefinitions.size do
    throwError "Incomplete or duplicated retained-compact-original-phase-slice private body inventory"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut allBodyCount := 0
  let mut allRuleCount := 0
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let modulePrivate := requiredPrivate.filter (fun row ↦ row.2.1 == owner)
    unless names.size >= moduleRequired.size + modulePrivate.size do
      throwError m!"Incomplete retained-compact-original-phase-slice actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Retained-compact-original-phase-slice actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Retained-compact-original-phase-slice actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the retained compact original-phase slice package: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial retained-compact-original-phase-slice declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing retained-compact-original-phase-slice stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained-compact-original-phase-slice axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("required_private", toJson (resolvedPrivate.contains name)),
        ("required_structure_contract", toJson (structuralNames.contains name)),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("type_closed", toJson true),
        ("stored_body_checked", toJson value.isSome),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson (value.map (fun body ↦ (hash body).toNat))),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_private", toJson modulePrivate.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_structures", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("public_definition_bodies", toJson ((printedPublicBodies.filter names.contains).size)),
      ("private_definition_bodies", toJson ((printedPrivateBodies.filter names.contains).size)),
      ("structure_contracts", toJson ((structuralNames.filter names.contains).size)),
      ("stored_bodies_checked", toJson moduleBodyCount),
      ("recursor_rules_checked", toJson moduleRuleCount),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate ++ structuralNames do
    unless allNames.contains name do
      throwError m!"Retained-compact-original-phase-slice printed contract was omitted from the exhaustive scan: {name}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_private", toJson requiredPrivate.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson contractDefinitions.size),
    ("required_structures", toJson structureContracts.size),
    ("structure_constructors", toJson constructorCount),
    ("direct_structure_fields", toJson directFieldCount),
    ("public_definition_bodies", toJson printedPublicBodies.size),
    ("private_definition_bodies", toJson printedPrivateBodies.size),
    ("stored_bodies_checked", toJson allBodyCount),
    ("recursor_rules_checked", toJson allRuleCount),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_TOTAL {summary.compress}"
