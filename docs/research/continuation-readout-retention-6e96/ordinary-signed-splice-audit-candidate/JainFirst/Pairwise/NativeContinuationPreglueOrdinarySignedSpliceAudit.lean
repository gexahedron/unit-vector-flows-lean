module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch
public import JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly
public import JainFirst.Pairwise.NativeContinuationPreglueNegativeOrdinarySplice
public import JainFirst.Pairwise.NativeContinuationPregluePositiveOrdinarySplice
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch
import all JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly
import all JainFirst.Pairwise.NativeContinuationPreglueNegativeOrdinarySplice
import all JainFirst.Pairwise.NativeContinuationPregluePositiveOrdinarySplice
import Lean

/-!
# Actual-origin audit of the original ordinary signed splice suppliers

The fourteen frozen implementation owners contain forty-nine public theorem
contracts and eighteen explicit private theorem contracts. All complete
required types are printed. Every actual-origin declaration is checked,
including generated declarations from the source-local instance commands
and proof-local instance bindings. No generated name or count is assumed.

The audited suppliers keep the original ordinary chart, recovery Q, preglue
family T, central chart/state, weight, complete planes and original physical
phase. Both actual signed callers assemble the forward and reverse maps,
commutator bounds, phase response and original component data. No desired
inverse or commutator is introduced by this audit.

The fourteen implementation files are unchanged source-reviewed candidates.
The HALF prerequisite remains pending genuine fresh acceptance. This package
is research-only: a production baseline must first retain the accepted HALF
sources and exact inherited dependencies. No partial build is acceptance.

Only the explicit source inventory, record tags, diagnostic labels and this
documentation specialize the accepted component checker. Its complete
stored-type, stored-body, recursor, safety, recursive-axiom and actual-origin
checks remain unchanged. All original full contracts require independent
review from genuine fresh output. The full owned action remains Open.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch, `JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly, `JainFirst.Pairwise.NativeContinuationPreglueNegativeOrdinarySplice, `JainFirst.Pairwise.NativeContinuationPregluePositiveOrdinarySplice]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.originalOrdinary_recovery_readout_local, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.originalOrdinary_tubeFrame_boundary_plane, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.originalOrdinary_recovery_boundary_readout_maps, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.eventually_negative_originalOrdinary_boundary_readout_maps, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.eventually_positive_originalOrdinary_boundary_readout_maps, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalOrdinary_cutoff_maps, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalOrdinary_cutoff_maps, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCutoff_nativeFibrePatch_ae, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCutoff_nativeFibreSourceCut_ae, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalOrdinary_unweighted_patch_cuts, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalOrdinary_unweighted_patch_cuts, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalOrdinary_halfStrip_completedCoefficients, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalOrdinary_halfStrip_completedCoefficients, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalOrdinary_cutoff_commutators, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalOrdinary_cutoff_commutators, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryToPreglueReadout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryReadout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglue_ordinary_readout_inverse, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryToPreglueReadout_mem_stage_plane, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryReadout_mem_stage_plane, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_beyond_ordinary_readout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_beyond_ordinary_readout_inverse, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_beyond_framedCentre_eventuallyEq_ordinary, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_beyond_ambient_derivative_eq_ordinary, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_beyond_framedCentre_residual_zero, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_beyond_ordinary_readout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_beyond_ordinary_readout_inverse, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_beyond_framedCentre_eventuallyEq_ordinary, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_beyond_ambient_derivative_eq_ordinary, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_beyond_framedCentre_residual_zero, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_beyond_ordinary_readout_stage_planes, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_beyond_ordinary_readout_stage_planes, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.scaled_phase_physicalPatchedColumn_of_vector_readback, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.reference_frame_of_actual_tube_comparison, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.originalReferencePhase_translation_density_continuous, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.originalReferencePhase_actualPatch_translation_readback, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.originalReferencePhase_scaled_actualPatch, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.originalReferencePhase_negative_actualPatch_error, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.originalReferencePhase_positive_actualPatch_error, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalOrdinary_phasePatch, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalOrdinary_phasePatch, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalCompact_physicalColumn_response, `JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalCompact_physicalColumn_response, `JainFirst.Pairwise.NativeContinuationPreglueCompactPhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.completed_smoothWeight_operator_eq, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.native_signed_twoPatch_partitions, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_accuracy_eventually_signedSplice_budgets, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_weighted_onePhaseInverse_of_actual_twoPatch, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalOrdinary_onePhaseInverse, `JainFirst.Pairwise.NativeContinuationPreglueNegativeOrdinarySplice, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalOrdinary_onePhaseInverse, `JainFirst.Pairwise.NativeContinuationPregluePositiveOrdinarySplice, "theorem")]
  let contractDefinitions : Array Name := #[]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.recoveryFrame_stripMap_continuous, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryFrameLocal, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.recoveryBoundary_linearEquiv_planes, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryBoundaryFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCutoffPair_of_local_frames, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCutoff_actualAmbient_contDiffAt, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCutoff_unweighted_norms, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryUnweightedCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCompleted_weightedDefects_le, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCompletedCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCutoff_canonical_longitudinal, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCutoff_closedFrames_of_recovery, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinary_centre_domain, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinary_centre_geometry, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinary_vertical_atCentre, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinary_reader_atCentre, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCollar_boundary_closed, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutCollars, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.referenceMoment_error_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryRecoveryCoordinates_zero_of_ambient_zero, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.eventually_ratio_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.OrdinaryAssembly, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinarySplice_originalCoefficient, `JainFirst.Pairwise.NativeContinuationPreglueNegativeOrdinarySplice, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positiveOrdinarySplice_originalCoefficient, `JainFirst.Pairwise.NativeContinuationPregluePositiveOrdinarySplice, "theorem")]
  let privateContractDefinitions : Array Name := #[]
  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[]
  unless owners.size == 14 && required.size == 49 && contractDefinitions.size == 0 &&
      requiredPrivate.size == 18 && privateContractDefinitions.size == 0 &&
      structureContracts.size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 49 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 18 do
    throwError "Ordinary signed splice source inventory changed"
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
      throwError m!"Open ordinary-signed-splice {part}: {name}"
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
      throwError m!"Incomplete ordinary-signed-splice {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete ordinary-signed-splice {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Ordinary-signed-splice contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Ordinary-signed-splice contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Ordinary-signed-splice contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Ordinary-signed-splice contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Ordinary-signed-splice contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Ordinary-signed-splice contract is not a public head: {name}"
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
    logInfo m!"ORDINARY_SIGNED_SPLICE_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Ordinary-signed-splice body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"ORDINARY_SIGNED_SPLICE_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary-signed-splice implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary-signed-splice implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary-signed-splice owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary-signed-splice owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Ordinary-signed-splice owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the fourteen-owner ordinary signed splice audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Ordinary-signed-splice public body contract is absent from inventory: {contractName}"
  for contractName in privateContractDefinitions do
    unless requiredPrivate.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Ordinary-signed-splice private body contract is absent from inventory: {contractName}"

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
      throwError m!"Duplicate ordinary-signed-splice required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated ordinary-signed-splice public body inventory"

  let mut seenStructures : Array Name := #[]
  let mut structuralNames : Array Name := #[]
  let mut constructorCount := 0
  let mut directFieldCount := 0
  for (structureName, owner, expectedFields, expectedParents) in structureContracts do
    if seenStructures.contains structureName then
      throwError m!"Duplicate ordinary-signed-splice structure contract: {structureName}"
    seenStructures := seenStructures.push structureName
    unless required.any (fun row ↦ row.1 == structureName && row.2.1 == owner && row.2.2 == "inductive") do
      throwError m!"Ordinary-signed-splice structure is absent from public inventory: {structureName}"
    let some structureInfo := getStructureInfo? fullEnv structureName
      | throwError m!"Ordinary-signed-splice inductive lacks registered structure metadata: {structureName}"
    unless structureInfo.structName == structureName && structureInfo.fieldNames == expectedFields &&
        structureInfo.fieldInfo.size == expectedFields.size do
      throwError m!"Ordinary-signed-splice direct structure fields changed: {structureName}"
    unless structureInfo.parentInfo.map (fun p ↦ p.structName) == expectedParents do
      throwError m!"Ordinary-signed-splice structure parents changed: {structureName}"
    let structureConstant ← checkedInfo structureName owner "inductive" true
    let .inductInfo inductiveValue := structureConstant
      | throwError m!"Ordinary-signed-splice structure is not an inductive: {structureName}"
    let constructorName := structureName ++ `mk
    unless inductiveValue.ctors == [constructorName] do
      throwError m!"Ordinary-signed-splice structure constructor inventory changed: {structureName}"
    let constructorConstant ← checkedInfo constructorName owner "constructor" true
    let .ctorInfo ctorValue := constructorConstant
      | throwError m!"Ordinary-signed-splice constructor has the wrong kind: {constructorName}"
    unless ctorValue.induct == structureName && ctorValue.numFields == expectedFields.size do
      throwError m!"Ordinary-signed-splice constructor belongs to a different structure or field inventory: {constructorName}"
    if structuralNames.contains constructorName then
      throwError m!"Ordinary-signed-splice structural declaration counted twice: {constructorName}"
    structuralNames := structuralNames.push constructorName
    constructorCount := constructorCount + 1
    emitType "STRUCTURE_CTOR" constructorName owner constructorConstant [
      ("structure", toJson structureName.toString),
      ("parameter_count", toJson ctorValue.numParams),
      ("field_count", toJson ctorValue.numFields)]
    let mut parentRows : Array Json := #[]
    for parent in structureInfo.parentInfo do
      unless parent.subobject do
        throwError m!"Ordinary-signed-splice expected an embedded structure parent: {structureName}"
      unless structureInfo.fieldInfo.any (fun field ↦
          field.projFn == parent.projFn && field.subobject? == some parent.structName) do
        throwError m!"Ordinary-signed-splice parent does not match a direct subobject field: {structureName}"
      parentRows := parentRows.push (Json.mkObj [
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("subobject", toJson parent.subobject)])
    for fieldName in structureInfo.fieldNames do
      let some field := getFieldInfo? fullEnv structureName fieldName
        | throwError m!"Missing ordinary-signed-splice direct field metadata: {structureName}.{fieldName}"
      unless field.projFn == structureName ++ fieldName do
        throwError m!"Ordinary-signed-splice direct projection name changed: {structureName}.{fieldName}"
      if let some parentName := field.subobject? then
        unless expectedParents.contains parentName do
          throwError m!"Ordinary-signed-splice unexpected embedded parent field: {field.projFn}"
      let fieldConstant ← checkedInfo field.projFn owner "definition" true
      if structuralNames.contains field.projFn then
        throwError m!"Ordinary-signed-splice structural declaration counted twice: {field.projFn}"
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
    logInfo m!"ORDINARY_SIGNED_SPLICE_STRUCTURE {structureRow.compress}"
  unless constructorCount == 0 && directFieldCount == 0 && structuralNames.size == 0 do
    throwError "Ordinary-signed-splice structure constructor/field totals changed"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  let mut printedPrivateBodies : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  -- Eighteen explicit private theorem contracts are resolved; generated origins are still exhaustive.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate ordinary-signed-splice private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Ordinary-signed-splice private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous ordinary-signed-splice private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Ordinary-signed-splice private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
    if privateContractDefinitions.contains userName then
      emitBody name owner info [("user_name", toJson userName.toString)]
      printedPrivateBodies := printedPrivateBodies.push name
  unless printedPrivateBodies.size == privateContractDefinitions.size do
    throwError "Incomplete or duplicated ordinary-signed-splice private body inventory"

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
      throwError m!"Incomplete ordinary-signed-splice actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Ordinary-signed-splice actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Ordinary-signed-splice actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the ordinary signed splice package: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial ordinary-signed-splice declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing ordinary-signed-splice stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary-signed-splice axiom in {name}: {axiomName}"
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
      logInfo m!"ORDINARY_SIGNED_SPLICE_AXIOMS {row.compress}"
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
    logInfo m!"ORDINARY_SIGNED_SPLICE_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate ++ structuralNames do
    unless allNames.contains name do
      throwError m!"Ordinary-signed-splice printed contract was omitted from the exhaustive scan: {name}"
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
  logInfo m!"ORDINARY_SIGNED_SPLICE_TOTAL {summary.compress}"
