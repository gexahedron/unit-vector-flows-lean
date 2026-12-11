module

public import JainFirst.Unconditional.RelativeContinuationFredholm.UniversalPacketAttachment
import all JainFirst.Unconditional.RelativeContinuationFredholm.UniversalPacketAttachment
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
import all JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import Lean

/-! Audit of the same-packet attachment. This adds coverage; it does not replace any of
PR256's original owned roots or six exhaustive audits. It inventories every
actual-origin declaration of the additive adapter, audits recursive axioms,
and emits complete elaborated types for every actual-origin declaration plus
every available definition, theorem and opaque body, including private ones. The literal inherited section and nine-block native
predicate are also expanded, with exact owner checks. -/

open Lean Elab Command

private def samePacketAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => samePacketAuditEraseIndent f
  | .append f g => .append (samePacketAuditEraseIndent f) (samePacketAuditEraseIndent g)
  | .group f behavior => .group (samePacketAuditEraseIndent f) behavior
  | .tag n f => .tag n (samePacketAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Unconditional.RelativeContinuationFredholm.UniversalPacketAttachment
  let required : Array (Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.stateLinearization, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingNativeFredholmPacket, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingNativeFredholmPacket.mk, "constructor"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_retainedMovingNativeFredholmPacket, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingNativeFredholmPacket.to_nativeSectionAt, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingNativeFredholmPacket.native_and_conditionalOnto, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingNativeFredholmPacket.section_onto, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.retainedMovingNativeFredholmPacket, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.retainedMovingNativeFredholmPacket_native_and_geometric_and_onto, "theorem")]
  unless required.size == 9 do
    throwError "Same-packet adapter audit requires exactly nine specified public heads"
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
  let reprExpr := fun (e : Expr) ↦ (samePacketAuditEraseIndent (repr e)).pretty
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Same-packet adapter implementation origin is missing"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Same-packet adapter must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Same-packet adapter must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Same-packet adapter actual-origin inventory is empty"
  for (name, expectedKind) in required do
    unless names.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing, wrong-origin or non-exported same-packet head: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing same-packet declaration info: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Wrong same-packet declaration kind: {name}"
  let mut observedAxioms : Array Name := #[]
  let mut publicCount := 0
  let mut privateCount := 0
  let mut definitionCount := 0
  let mut valueCount := 0
  for name in names do
    let some info := fullEnv.find? name
      | throwError m!"Missing actual-origin declaration: {name}"
    match info with
    | .axiomInfo _ => throwError m!"Same-packet implementation declares an axiom: {name}"
    | _ => pure ()
    if info.isUnsafe || info.isPartial then
      throwError m!"Unsafe or partial same-packet declaration: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Open same-packet elaborated type: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive same-packet axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let exported := publicEnv.contains name && !isPrivateName name
    if isPrivateName name then privateCount := privateCount + 1
    if exported then publicCount := publicCount + 1
    if kindOf info == "definition" then definitionCount := definitionCount + 1
    let body ← match info.value? (allowOpaque := true) with
      | some value => do
        if value.hasMVar || value.hasFVar || value.hasLooseBVars then
          throwError m!"Open same-packet declaration body: {name}"
        valueCount := valueCount + 1
        pure (toJson (reprExpr value))
      | none => pure Json.null
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson exported),
      ("required_public", toJson (required.any (fun pair ↦ pair.1 == name))),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type", toJson (reprExpr info.type)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("body", body),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"RELATIVE_SAME_PACKET_DECLARATION {row.compress}"
  let inheritedDefinitions : Array (Name × Name) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap,
      `JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.RetainedMovingNativeSectionFor,
      `JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment)]
  for (name, expectedOwner) in inheritedDefinitions do
    unless publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing inherited same-packet definition: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Missing inherited same-packet owner: {name}"
    unless fullEnv.header.moduleNames[idx.toNat]! == expectedOwner do
      throwError m!"Wrong inherited same-packet owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing inherited same-packet declaration: {name}"
    unless kindOf info == "definition" do
      throwError m!"Inherited same-packet body is not a definition: {name}"
    if info.isUnsafe || info.isPartial then
      throwError m!"Unsafe or partial inherited same-packet declaration: {name}"
    let some body := info.value?
      | throwError m!"Missing inherited same-packet definition body: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars ||
        body.hasMVar || body.hasFVar || body.hasLooseBVars then
      throwError m!"Open inherited same-packet type/body: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive inherited same-packet axiom: {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson expectedOwner.toString),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type", toJson (reprExpr info.type)),
      ("body", toJson (reprExpr body)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"RELATIVE_SAME_PACKET_INHERITED_DEFINITION {row.compress}"
  let summary := Json.mkObj [
    ("origins", toJson (1 : Nat)),
    ("declarations", toJson names.size),
    ("private", toJson privateCount),
    ("exported_types", toJson publicCount),
    ("all_actual_origin_types", toJson names.size),
    ("definition_bodies", toJson definitionCount),
    ("all_available_declaration_bodies", toJson valueCount),
    ("required_public", toJson required.size),
    ("inherited_definition_bodies", toJson inheritedDefinitions.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_SAME_PACKET_SUMMARY {summary.compress}"
