module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHAnalyticLoop
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHAnalyticLoop
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHEndFrames
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHEndFrames
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHLocalChart
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHLocalChart
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNativePhase
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNativePhase
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeBudget
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeBudget
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeFrame
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeFrame
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeRadius
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeRadius
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPacket
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPacket
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPairedRoundEnds
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPairedRoundEnds
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalFrame
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalFrame
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalRelativeIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrism
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrism
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClass
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClass
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClosedDifference
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClosedDifference
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRelativeIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRoundReadback
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRoundReadback
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHSelectedLocalChart
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHSelectedLocalChart
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHStateIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHStateIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeCoefficients
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeCoefficients
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeEndPackage
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeEndPackage
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeFeatureTail
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeFeatureTail
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeProjectors
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeProjectors
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRates
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRates
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRawTrace
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRawTrace
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex
import Lean

/-! Exhaustive actual-origin, public-type, kind and recursive-axiom audit of every owned implementation module in the designated continuation actual index attachment contribution. All private and generated declarations are included by module ownership. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def continuationActualIndexAttachmentAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => continuationActualIndexAttachmentAuditEraseIndent f
  | .append f g =>
      .append (continuationActualIndexAttachmentAuditEraseIndent f) (continuationActualIndexAttachmentAuditEraseIndent g)
  | .group f behavior => .group (continuationActualIndexAttachmentAuditEraseIndent f) behavior
  | .tag n f => .tag n (continuationActualIndexAttachmentAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHAnalyticLoop, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalAnalyticLoop_of_normalizedStates, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHEndFrames, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_rawComplexFrame_const_on_physicalEnd, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHLocalChart, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_localStateChart_of_originalEnds, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNativePhase, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_nativePhase_of_originalCollaredPair, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeBudget, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteNeckInverseGraph_ambient_firstJetBound_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeFrame, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_inverseCenter_certifiedFramePackage_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeRadius, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_sameCompactReadoutRadius_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPacket, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.finiteH_stateIndex_of_originalPacketWeight, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPairedRoundEnds, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_roundCopiedEndMatch, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalFrame, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHPhysicalVerticalFrame, "definition"),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHPhysicalVerticalFrame_apply, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalRelativeIndex, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_finiteH_originalPhysicalRelativeIndex_of_originalPacketWeight, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrism, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHTaperedCenter, "definition"),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHTaperedCenter_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHTaperedCenter_readback, "theorem"),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollarPrism_start, "theorem"),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHTaperedCenter_sameEnds, "theorem"),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollarPrism_lower, "theorem"),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollarPrism_upper, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClass, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollarPair_signedDifference_eq_tapered, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrismClosedDifference, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollaredClosedDifference_eq_tapered, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRelativeIndex, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollaredRelativeIndex_of_normalizedStates, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRoundReadback, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_roundFrameReadback, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHSelectedLocalChart, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteHTaperedClock, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_finiteH_originalPacket_localStateChart, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHStateIndex, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_stateIndex_of_originalGeometry, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeCoefficients, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedFrozenCoefficientRate_of_originalSignedJets_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeEndPackage, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteTranslatedSelectedH_endPackage_of_originalPacketWeight_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeFeatureTail, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeProjectors, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_traceProjectorRate_of_originalSignedJets_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRates, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeRawTrace, #[
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedRawTraceProfiles_of_originalSignedJets_nonnegative, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalAnalyticLoop_of_normalizedStates, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalSelectedSpectra, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalPacketWeight, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalPhysicalRelativeIndex_of_originalPacketWeight, "theorem")]),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalCollaredRelativeIndex_of_originalPacketWeight, "theorem")])]
  unless scopes.size == 29 do
    throwError "Continuation actual index must audit exactly 29 implementation origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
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
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationActualIndexAttachment." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation actual index attachment source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Incomplete continuation actual index attachment public-head audit inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated continuation actual index attachment origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation actual index attachment implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation actual index attachment origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation actual index attachment origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty continuation actual index attachment actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated continuation actual index attachment required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported continuation actual index attachment public head: {name}"
      if isPrivateName name then
        throwError m!"Required continuation actual index attachment head is private: {name}"
      unless names.contains name do
        throwError m!"Required continuation actual index attachment head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing continuation actual index attachment declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating continuation actual index attachment declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation actual index attachment axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((continuationActualIndexAttachmentAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_ACTUAL_INDEX_ATTACHMENT_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_ACTUAL_INDEX_ATTACHMENT_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 37 do
    throwError "Continuation actual index attachment must audit exactly 37 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_ACTUAL_INDEX_ATTACHMENT_SUMMARY {summary.compress}"

