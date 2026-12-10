module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
public import JainFirst.Analysis.TubeHamiltonianResidualCovariance
import all JainFirst.Analysis.TubeHamiltonianResidualCovariance
public import JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet
import all JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal
import all JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol
import Lean

/-!
# Prospective audit of the whole ordinary half-strip raw-symbol package

UNCOMPILED SOURCE-ONLY CANDIDATE. No compiler or mathematical acceptance is
claimed for these eleven implementation owners by this file.

The explicit contracts are thirty-three public theorem types, twelve public
definition types and bodies, and five private helper theorem types at their
exact module origins. The source inventory also records twenty local instances;
their actual elaborated declarations and every other generated declaration are
included by the exhaustive module-origin traversal, without predicting counts.

The same original C, Q, T, delta, tube radius, physical source shifts and actual
nonzero residual corrections are retained by the implementation. This package
does not assert the final completed operator estimate or sliced inverse.

From kindOf onward the accepted comparison checker is byte-identical after
only diagnostic-label and record-tag substitution. Ownership uses the actual
module-origin table; closed types, all available stored bodies and recursor
rules are checked. Recursive axioms are restricted to propext,
Classical.choice and Quot.sound. Unsafe/partial declarations, absent public
heads, incomplete rendering and omitted origin contracts are rejected.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout,
    `JainFirst.Analysis.TubeHamiltonianResidualCovariance,
    `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance,
    `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentToPreglueReadout, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToComponentReadout, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_preglue_component_readout_bounds, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_preglue_component_bounds_atNativeSolution, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryToPreglueReadout, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryReadout, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_preglue_ordinary_readout_bounds, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreToPreglueReadout, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryOffCentreReadout, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_regional_preglue_ordinary_offCentre_readout_bounds, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreReadout_eq_frames, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreReadout_inverse, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout, "theorem"),
    (`JainFirst.Analysis.tubeReaderResidualCoefficient, `JainFirst.Analysis.TubeHamiltonianResidualCovariance, "definition"),
    (`JainFirst.Analysis.tubeResidualH_hasFDerivAt_apply_with_residual, `JainFirst.Analysis.TubeHamiltonianResidualCovariance, "theorem"),
    (`JainFirst.Analysis.tubeResidualH_derivative_conjugate_with_residual, `JainFirst.Analysis.TubeHamiltonianResidualCovariance, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.ambientShift, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "definition"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.contDiffAt_ambientShift, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.vertical_ambientShift, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.horizontal_ambientShift, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.ambientShift_reader_frame, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.tubeResidualH_ambientShift_eq_pair, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "theorem"),
    (`JainFirst.Analysis.coefficientJetResidual, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "definition"),
    (`JainFirst.Analysis.fderiv_coefficientJetResidual, `JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryAmbientData_contDiffAt, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.heightTubeResidual_eq_pair, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryAmbientFirstJet_eq_finite, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientFirstJet_eq_finite, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientReaderCorrection, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreAmbientReaderCorrection, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientVertical_eq_readout, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryAmbientVertical_eq_readout, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.actualOffCentreReadout_contDiffAt, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.actualOffCentreAmbientVertical_compatibility, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.actualOffCentreFirstJet_covariance_with_residual, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCommonMetricReader, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_originalOrdinary_commonReader_fibre_deriv_bound, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientResidual_eq_native, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientReaderCorrection_eq_physical, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.actualOffCentreAmbientResidual_eq_native, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_actualOffCentre_readerCorrection_bound, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_originalOrdinary_centreCovariance_bound, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_negative_ambient_residual_global_exp, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_positive_ambient_residual_global_exp, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientGlobal, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_negative_originalOrdinary_halfStrip_symbol_small, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_positive_originalOrdinary_halfStrip_symbol_small, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol, "theorem")]
  let contractDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.componentToPreglueReadout,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToComponentReadout,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryToPreglueReadout,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryReadout,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreToPreglueReadout,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryOffCentreReadout,
    `JainFirst.Analysis.tubeReaderResidualCoefficient,
    `JainFirst.NativeInterface.V2.SpatialStripTube.ambientShift,
    `JainFirst.Analysis.coefficientJetResidual,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientReaderCorrection,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreAmbientReaderCorrection,
    `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryCommonMetricReader]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_uniform_compactReader_firstJet, `JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.pointJet_clm_apply, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.heightTubeAmbientResidual_zero_eq_vertical, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryHalfStrip_errorFactors_le, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryHalfStrip_readback_at, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol, "theorem")]

  unless owners.size == 11 && required.size == 45 && contractDefinitions.size == 12 &&
      requiredPrivate.size == 5 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 33 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 12 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 5 do
    throwError "Ordinary half-strip symbol prospective source inventory changed"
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
      throwError m!"Open ordinary half-strip symbol {part}: {name}"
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
      throwError m!"Incomplete ordinary half-strip symbol {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete ordinary half-strip symbol {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Ordinary half-strip symbol contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Ordinary half-strip symbol contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Ordinary half-strip symbol contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Ordinary half-strip symbol contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Ordinary half-strip symbol contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Ordinary half-strip symbol contract is not a public head: {name}"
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
    logInfo m!"ORDINARY_HALFSTRIP_SYMBOL_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Ordinary half-strip symbol body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"ORDINARY_HALFSTRIP_SYMBOL_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary half-strip symbol implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary half-strip symbol implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary half-strip symbol owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary half-strip symbol owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Ordinary half-strip symbol owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the five-owner ordinary half-strip symbol audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Ordinary half-strip symbol public body contract is absent from inventory: {contractName}"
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
      throwError m!"Duplicate ordinary half-strip symbol required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated ordinary half-strip symbol public body inventory"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate ordinary half-strip symbol private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Ordinary half-strip symbol private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous ordinary half-strip symbol private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Ordinary half-strip symbol private contract is not private: {name}"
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
      throwError m!"Incomplete ordinary half-strip symbol actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Ordinary half-strip symbol actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Ordinary half-strip symbol actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the ordinary half-strip symbol contribution: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial ordinary half-strip symbol declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing ordinary half-strip symbol stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary half-strip symbol axiom in {name}: {axiomName}"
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
      logInfo m!"ORDINARY_HALFSTRIP_SYMBOL_AXIOMS {row.compress}"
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
    logInfo m!"ORDINARY_HALFSTRIP_SYMBOL_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate do
    unless allNames.contains name do
      throwError m!"Ordinary half-strip symbol printed contract was omitted from the exhaustive scan: {name}"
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
  logInfo m!"ORDINARY_HALFSTRIP_SYMBOL_TOTAL {summary.compress}"
