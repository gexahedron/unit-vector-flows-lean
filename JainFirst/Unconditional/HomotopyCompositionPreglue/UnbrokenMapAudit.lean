module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.UnbrokenMap
import all JainFirst.Unconditional.HomotopyCompositionPreglue.UnbrokenMap
import all JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits
import Lean

/-! UNCOMPILED additive audit proposal. Keep the original PR246 seven-origin
Audit unchanged and add this separate root. Every new originating declaration,
private/generated ones included, has its complete type and available body emitted
and its recursive axioms checked. New axioms and unsafe/partial declarations are
rejected. The inherited exact packet constructors, selectors and remaining index
predicate are inspected with owner/kind checks; no smaller packet is substituted. -/

open Lean Elab Command

private def sameExtractionAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => sameExtractionAuditEraseIndent f
  | .append f g => .append (sameExtractionAuditEraseIndent f) (sameExtractionAuditEraseIndent g)
  | .group f behavior => .group (sameExtractionAuditEraseIndent f) behavior
  | .tag n f => .tag n (sameExtractionAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Unconditional.HomotopyCompositionPreglue.UnbrokenMap
  let required : Array (Name × String) := #[
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedPacket_uniformlyConverges, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedPacket_selected_uniformlyConverges, "theorem")]
  unless required.size == 2 do
    throwError "Same-extraction adapter audit requires exactly two specified public heads"
  let knownCompositionOrigins : Array Name := #[
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Main,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Application,
    owner,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.UnbrokenMapAudit]
  for imported in fullEnv.header.moduleNames do
    if imported.toString.startsWith "JainFirst.Unconditional.HomotopyCompositionPreglue." then
      unless knownCompositionOrigins.contains imported do
        throwError m!"Unknown composition implementation origin in same-extraction audit: {imported}"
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
  let reprExpr := fun (e : Expr) ↦ (sameExtractionAuditEraseIndent (repr e)).pretty
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Same-extraction adapter implementation origin is missing"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Same-extraction adapter must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Same-extraction adapter must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Same-extraction adapter actual-origin inventory is empty"
  for (name, expectedKind) in required do
    unless names.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing, wrong-origin or non-exported same-extraction head: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing same-extraction declaration info: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Wrong same-extraction declaration kind: {name}"
  let mut observedAxioms : Array Name := #[]
  let mut publicCount := 0
  let mut privateCount := 0
  let mut definitionCount := 0
  let mut valueCount := 0
  for name in names do
    let some info := fullEnv.find? name
      | throwError m!"Missing actual-origin declaration: {name}"
    match info with
    | .axiomInfo _ => throwError m!"Same-extraction implementation declares an axiom: {name}"
    | _ => pure ()
    if info.isUnsafe || info.isPartial then
      throwError m!"Unsafe or partial same-extraction declaration: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Open same-extraction elaborated type: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive same-extraction axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let exported := publicEnv.contains name && !isPrivateName name
    if isPrivateName name then privateCount := privateCount + 1
    if exported then publicCount := publicCount + 1
    if kindOf info == "definition" then definitionCount := definitionCount + 1
    let body ← match info.value? (allowOpaque := true) with
      | some value => do
        if value.hasMVar || value.hasFVar || value.hasLooseBVars then
          throwError m!"Open same-extraction declaration body: {name}"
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
    logInfo m!"COMPOSITION_SAME_EXTRACTION_DECLARATION {row.compress}"
  let inheritedDefinitions : Array (Name × Name) := #[
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedThresholds,
      `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedPacket,
      `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedIndexZeroUnbrokenConvergence,
      `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits)]
  for (name, expectedOwner) in inheritedDefinitions do
    unless publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing inherited same-extraction definition: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Missing inherited same-extraction owner: {name}"
    unless fullEnv.header.moduleNames[idx.toNat]! == expectedOwner do
      throwError m!"Wrong inherited same-extraction owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing inherited same-extraction declaration: {name}"
    unless kindOf info == "definition" do
      throwError m!"Inherited same-extraction body is not a definition: {name}"
    if info.isUnsafe || info.isPartial then
      throwError m!"Unsafe or partial inherited same-extraction declaration: {name}"
    let some body := info.value?
      | throwError m!"Missing inherited same-extraction definition body: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars ||
        body.hasMVar || body.hasFVar || body.hasLooseBVars then
      throwError m!"Open inherited same-extraction type/body: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive inherited same-extraction axiom: {name}: {axiomName}"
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
    logInfo m!"COMPOSITION_SAME_EXTRACTION_INHERITED_DEFINITION {row.compress}"
  let inheritedConstructors : Array Name := #[
    `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedOrderedThresholds.mk,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedOrderedPacket.mk]
  let packetOwner := `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits
  for name in inheritedConstructors do
    unless publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing inherited same-extraction constructor: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Missing inherited same-extraction constructor owner: {name}"
    unless fullEnv.header.moduleNames[idx.toNat]! == packetOwner do
      throwError m!"Wrong inherited same-extraction constructor owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing inherited same-extraction constructor info: {name}"
    unless kindOf info == "constructor" do
      throwError m!"Wrong inherited same-extraction constructor kind: {name}"
    if info.isUnsafe || info.isPartial || info.type.hasMVar ||
        info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Unsafe, partial or open inherited same-extraction constructor: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive same-extraction constructor axiom: {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson packetOwner.toString),
      ("kind", toJson (kindOf info)),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type", toJson (reprExpr info.type)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"COMPOSITION_SAME_EXTRACTION_INHERITED_CONSTRUCTOR {row.compress}"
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
    ("inherited_constructor_types", toJson inheritedConstructors.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPOSITION_SAME_EXTRACTION_SUMMARY {summary.compress}"
