module

public import JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators
import all JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators
public import JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators
import all JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators
public import JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps
import all JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps
public import JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect
import all JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight
public import JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance
import all JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance
public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
public import JainFirst.Analysis.SpatialCoefficientFirstJetLp
import all JainFirst.Analysis.SpatialCoefficientFirstJetLp
public import JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient
import all JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient
public import JainFirst.Pairwise.NativeFramedSectionCentreCoefficient
import all JainFirst.Pairwise.NativeFramedSectionCentreCoefficient
public import JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets
import Lean

/-!
# Exhaustive audit of the actual central cutoff commutator package

PROSPECTIVE SOURCE CANDIDATE. This file claims no compiler acceptance.

The thirteen implementation owners have fifty explicit public contracts:
forty-eight theorem types, two definition types and both definition bodies.
Thirteen private helper theorem types are bound to their exact module origins.
Thirty-two local instance commands are present in the source inventory.
Every actual generated declaration is traversed by compiler origin; no
generated declaration count is guessed or substituted for that traversal.

All three state-coefficient owners and the uniform-frame owner are freshly
covered here. The original C, represented x, T, delta, tube radii, boundary
planes, full moving-frame jets and actual section offsets are retained.
This package constructs actual unweighted completed cutoff commutators;
it does not assert a final inverse or an original physical phase attachment.

From kindOf onward the accepted comparison checker is byte-identical after
only diagnostic-label and record-tag substitution. Closed types, stored
bodies and recursor rules are checked. Recursive axioms are restricted to
propext, Classical.choice and Quot.sound. Unsafe/partial declarations,
absent public heads, truncated rendering and omitted origin contracts reject.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators,
    `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators,
    `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps,
    `JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight,
    `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance,
    `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars,
    `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame,
    `JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining,
    `JainFirst.Analysis.SpatialCoefficientFirstJetLp,
    `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient,
    `JainFirst.Pairwise.NativeFramedSectionCentreCoefficient,
    `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalCentral_cutoff_commutators, `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalCentral_cutoff_commutators, `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_central_completedCoefficient_covariance, `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_central_completedCoefficient_covariance, `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalCentral_cutoff_maps, `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalCentral_cutoff_maps, `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps, "theorem"),
    (`JainFirst.Native.StripAnalysis.norm_longitudinalCutoff_symbol_defect, `JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect, "theorem"),
    (`JainFirst.Native.StripAnalysis.norm_stripJetOperator_fibreMap_commutator_le, `JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight.variableFrame_weighted_defect_eq, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight.norm_variableFrame_weighted_defect_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight.smoothWeight_directional_fibre_defect_ae, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight.norm_smoothWeight_directional_fibre_defect_ae, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight.smoothWeight_sameWeight_fibre_defect_ae, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight.norm_smoothWeight_directional_fibre_defect_le_of_distance, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_actualFirstJet_covariance, `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_actualFirstJet_covariance, `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_framedCentre_eq_component_on_central, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_framedCentre_eq_ordinary_beyond, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_readout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_readout_inverse, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_componentToPreglue_mem_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_preglueToComponent_mem_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_framedCentre_eventuallyEq_component, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_ambient_derivative_eq_component, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_central_framedCentre_residual_zero, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_framedCentre_eq_component_on_central, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_framedCentre_eq_ordinary_beyond, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_readout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_readout_inverse, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_componentToPreglue_mem_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_preglueToComponent_mem_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_framedCentre_eventuallyEq_component, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_ambient_derivative_eq_component, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_central_framedCentre_residual_zero, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentToPreglueReadout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToComponentReadout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglue_component_readout_inverse, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentToPreglueReadout_mem_lower_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentToPreglueReadout_mem_upper_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToComponentReadout_mem_lower_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToComponentReadout_mem_upper_plane, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.shiftedPairFirstJet_intertwines_of_eventuallyEq, `JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining, "theorem"),
    (`JainFirst.Analysis.exists_spatialCoefficientFirstJet_lp, `JainFirst.Analysis.SpatialCoefficientFirstJetLp, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.coordinate_firstJet_bound, `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.exists_stateCoefficient, `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.exists_centreCoefficient, `JainFirst.Pairwise.NativeFramedSectionCentreCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentToPreglueReadout, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToComponentReadout, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_preglue_component_readout_bounds, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_preglue_component_bounds_atNativeSolution, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "theorem")]
  let contractDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentToPreglueReadout,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToComponentReadout]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.central_smoothWeight_longitudinal, `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.central_exactCutoff_commutator, `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.centralCutoffPair_of_local_frames, `JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueCoefficientFirstJet_eq_pointFrozen, `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentPreglue_firstJet_covariance_of_germ, `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.actualCollar_boundary_mem_closedStrip, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.negative_componentPoint_from_central, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.positive_componentPoint_from_central, `JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.component_vertical_atState, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.component_leftInverse_atState, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglue_vertical_atCentre, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglue_leftInverse_atCentre, `JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_compactReader_firstJet, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "theorem")]

  unless owners.size == 13 && required.size == 50 && contractDefinitions.size == 2 &&
      requiredPrivate.size == 13 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 48 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 2 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 13 do
    throwError "Central cutoff commutators prospective source inventory changed"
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
      throwError m!"Open central cutoff commutators {part}: {name}"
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
      throwError m!"Incomplete central cutoff commutators {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete central cutoff commutators {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Central cutoff commutators contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Central cutoff commutators contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Central cutoff commutators contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Central cutoff commutators contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Central cutoff commutators contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Central cutoff commutators contract is not a public head: {name}"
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
    logInfo m!"CENTRAL_CUTOFF_COMMUTATORS_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Central cutoff commutators body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"CENTRAL_CUTOFF_COMMUTATORS_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate central cutoff commutators implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing central cutoff commutators implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Central cutoff commutators owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Central cutoff commutators owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Central cutoff commutators owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the thirteen-owner central cutoff commutators audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Central cutoff commutators public body contract is absent from inventory: {contractName}"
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
      throwError m!"Duplicate central cutoff commutators required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated central cutoff commutators public body inventory"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate central cutoff commutators private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Central cutoff commutators private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous central cutoff commutators private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Central cutoff commutators private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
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
      throwError m!"Incomplete central cutoff commutators actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Central cutoff commutators actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Central cutoff commutators actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the central cutoff commutators contribution: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial central cutoff commutators declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing central cutoff commutators stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive central cutoff commutators axiom in {name}: {axiomName}"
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
        ("required_structure_contract", toJson false),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("type_closed", toJson true),
        ("stored_body_checked", toJson value.isSome),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson (value.map (fun body ↦ (hash body).toNat))),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CENTRAL_CUTOFF_COMMUTATORS_AXIOMS {row.compress}"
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
      ("private_definition_bodies", toJson (0 : Nat)),
      ("structure_contracts", toJson (0 : Nat)),
      ("stored_bodies_checked", toJson moduleBodyCount),
      ("recursor_rules_checked", toJson moduleRuleCount),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CENTRAL_CUTOFF_COMMUTATORS_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate do
    unless allNames.contains name do
      throwError m!"Central cutoff commutators printed contract was omitted from the exhaustive scan: {name}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_private", toJson requiredPrivate.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson contractDefinitions.size),
    ("required_structures", toJson (0 : Nat)),
    ("structure_constructors", toJson (0 : Nat)),
    ("direct_structure_fields", toJson (0 : Nat)),
    ("public_definition_bodies", toJson printedPublicBodies.size),
    ("private_definition_bodies", toJson (0 : Nat)),
    ("stored_bodies_checked", toJson allBodyCount),
    ("recursor_rules_checked", toJson allRuleCount),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CENTRAL_CUTOFF_COMMUTATORS_TOTAL {summary.compress}"
