module

public import JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
import all JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
public import JainFirst.Unconditional.RelativeContinuationFredholm.RawEnds
import all JainFirst.Unconditional.RelativeContinuationFredholm.RawEnds
public import JainFirst.Unconditional.RelativeContinuationFredholm.RawGeometry
import all JainFirst.Unconditional.RelativeContinuationFredholm.RawGeometry
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrame
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrame
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingReference
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingReference
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrameEnds
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrameEnds
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingCoefficients
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingCoefficients
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingFeatureEnds
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingFeatureEnds
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingEndGeometry
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingEndGeometry
public import JainFirst.Unconditional.RelativeContinuationFredholm.JointFreeze
import all JainFirst.Unconditional.RelativeContinuationFredholm.JointFreeze
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingOneEnd
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingOneEnd
public import JainFirst.Unconditional.RelativeContinuationFredholm.Moving
import all JainFirst.Unconditional.RelativeContinuationFredholm.Moving
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingProduction
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingProduction
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingSelected
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingSelected
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
import Lean

/-! Exhaustive actual-origin audit of the relative section's signed-end
engine and exact reference construction. Every public, private and generated
declaration is recursively checked against the standard three axioms. Required
heads, kinds and full elaborated types are emitted for independent review.
The retained entry point is audited with its full type: the original
spectral-rate certificates construct the same section and its derivatives. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def relativeMovingSectionAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => relativeMovingSectionAuditEraseIndent f
  | .append f g =>
      .append (relativeMovingSectionAuditEraseIndent f) (relativeMovingSectionAuditEraseIndent g)
  | .group f behavior => .group (relativeMovingSectionAuditEraseIndent f) behavior
  | .tag n f => .tag n (relativeMovingSectionAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.RelativeContinuationFredholm.RawSection, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateSection_hasFDerivAt, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.exists_exactStateOperator, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator_isFredholm_of_signedEnds, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.RawEnds, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateCoefficient_limit_of_fullBackground, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.exactTimeReference, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.exists_actualSignedEndFrame_with_covariantDefect, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator_isFredholm_of_actualNormalizedEnds, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.RawGeometry, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePrincipal_eq_native_on_closedStrip, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePrincipal_eq_native_on_closedStrip_of_readoutTube, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrame, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_reference_fullAmbientFrameBounded_of_actualEndJets_withTransport, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingReference, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_movingReferenceReadout_withTransport, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrameEnds, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.relativeReference_frame_fullChordJet, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingCoefficients, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_coefficients_of_retained_readout_withFormulas, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingFeatureEnds, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.relativeReference_rawCentre_fullChordJet, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.relativeReferenceFrozenFeature, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.relativeReference_fullFeatureJet, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingEndGeometry, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.relativeReference_cap_mem_sourceTails, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.relativeReference_frozenReadoutGeometry, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.JointFreeze, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.jointCoefficients_atReference_eq_selected, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingOneEnd, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.exactRelativeMovingOneEnd, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.Moving, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.relativeReferenceBrane, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.actualRelativeMovingState_isFredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingProduction, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_actualRelativeMovingSection_fredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingSelected, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.RetainedMovingFredholmSectionAt, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingRelativeSection_fredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.RetainedMovingNativeSectionFor, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.RetainedMovingNativeFredholmSectionAt, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingNativeSection_fredholm, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.retainedMovingNativeSection_of_fredholmConstruction, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingCoefficientPacket_native_fredholm_onto, "theorem")])]
  unless scopes.size == 15 do
    throwError "Moving section must audit exactly 15 implementation origins"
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
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeContinuationFredholm." then
      unless owners.contains imp.module do
        throwError m!"Imported moving section source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated moving section origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing moving section implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Moving section origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Moving section origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty moving section actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated moving section required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported moving section public head: {name}"
      if isPrivateName name then
        throwError m!"Required moving section head is private: {name}"
      unless names.contains name do
        throwError m!"Required moving section head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing moving section declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating moving section declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive moving section axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((relativeMovingSectionAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"RELATIVE_MOVING_SECTION_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"RELATIVE_MOVING_SECTION_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 29 do
    throwError "Moving section must audit exactly 29 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_MOVING_SECTION_SUMMARY {summary.compress}"
