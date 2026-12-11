module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.CurrentApplication
import all JainFirst.Unconditional.HomotopyCompositionPreglue.CurrentApplication
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Application
import all JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Main
import Lean

/-! UNCOMPILED additive current-application audit. Preserve the original
seven-origin Audit and both component audits. Require the exact three new public
heads, inspect every new originating private/generated declaration and available
body, reject new axioms/unsafe/partial code, and audit recursive Std3 dependencies.
The inherited full original input constructor, actual-index selector, complete
convergence predicate and entire matched-pair carrier are emitted separately. -/

open Lean Elab Command

private def currentCompositionAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => currentCompositionAuditEraseIndent f
  | .append f g => .append (currentCompositionAuditEraseIndent f) (currentCompositionAuditEraseIndent g)
  | .group f behavior => .group (currentCompositionAuditEraseIndent f) behavior
  | .tag n f => .tag n (currentCompositionAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Unconditional.HomotopyCompositionPreglue.CurrentApplication
  let required : Array (Name × String) := #[
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedIndexZeroUnbrokenConvergence_of_original_regularity, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.originalSelectedFibreInputs_of_active_suppliers, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.exists_uniformSelectedPreglues_of_active_suppliers, "theorem")]
  unless required.size == 3 do
    throwError "Current-application audit requires exactly three specified public heads"
  let knownCompositionOrigins : Array Name := #[
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Main,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Application,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.UnbrokenMap,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.IndexZeroClosure,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalIndexZeroClosure,
    owner,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.CurrentApplicationAudit]
  for imported in fullEnv.header.moduleNames do
    if imported.toString.startsWith "JainFirst.Unconditional.HomotopyCompositionPreglue." then
      unless knownCompositionOrigins.contains imported do
        throwError m!"Unknown composition implementation origin in current-application audit: {imported}"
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
  let reprExpr := fun (e : Expr) ↦ (currentCompositionAuditEraseIndent (repr e)).pretty
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Current-application adapter implementation origin is missing"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Current-application adapter must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Current-application adapter must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Current-application adapter actual-origin inventory is empty"
  for (name, expectedKind) in required do
    unless names.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing, wrong-origin or non-exported current-application head: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing current-application declaration info: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Wrong current-application declaration kind: {name}"
  let mut observedAxioms : Array Name := #[]
  let mut publicCount := 0
  let mut privateCount := 0
  let mut definitionCount := 0
  let mut valueCount := 0
  for name in names do
    let some info := fullEnv.find? name
      | throwError m!"Missing actual-origin declaration: {name}"
    match info with
    | .axiomInfo _ => throwError m!"Current-application implementation declares an axiom: {name}"
    | _ => pure ()
    if info.isUnsafe || info.isPartial then
      throwError m!"Unsafe or partial current-application declaration: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Open current-application elaborated type: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive current-application axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let exported := publicEnv.contains name && !isPrivateName name
    if isPrivateName name then privateCount := privateCount + 1
    if exported then publicCount := publicCount + 1
    if kindOf info == "definition" then definitionCount := definitionCount + 1
    let body ← match info.value? (allowOpaque := true) with
      | some value => do
        if value.hasMVar || value.hasFVar || value.hasLooseBVars then
          throwError m!"Open current-application declaration body: {name}"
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
    logInfo m!"COMPOSITION_CURRENT_APPLICATION_DECLARATION {row.compress}"
  let inheritedDefinitions : Array (Name × Name) := #[
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalRegularIndexAt,
      `JainFirst.Unconditional.HomotopyCompositionPreglue.Application),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedIndexZeroUnbrokenConvergence,
      `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.FullZeroIndexPairs,
      `JainFirst.Unconditional.HomotopyCompositionPreglue.Main),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.fullZeroIndexPair,
      `JainFirst.Unconditional.HomotopyCompositionPreglue.Main)]
  for (name, expectedOwner) in inheritedDefinitions do
    unless publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing inherited current-application definition: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Missing inherited current-application owner: {name}"
    unless fullEnv.header.moduleNames[idx.toNat]! == expectedOwner do
      throwError m!"Wrong inherited current-application owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing inherited current-application declaration: {name}"
    unless kindOf info == "definition" do
      throwError m!"Inherited current-application body is not a definition: {name}"
    if info.isUnsafe || info.isPartial then
      throwError m!"Unsafe or partial inherited current-application declaration: {name}"
    let some body := info.value?
      | throwError m!"Missing inherited current-application definition body: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars ||
        body.hasMVar || body.hasFVar || body.hasLooseBVars then
      throwError m!"Open inherited current-application type/body: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive inherited current-application axiom: {name}: {axiomName}"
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
    logInfo m!"COMPOSITION_CURRENT_APPLICATION_INHERITED_DEFINITION {row.compress}"
  let inheritedConstructors : Array Name := #[
    `JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalSelectedFibreInputs.mk]
  let packetOwner := `JainFirst.Unconditional.HomotopyCompositionPreglue.Application
  for name in inheritedConstructors do
    unless publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing inherited current-application constructor: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Missing inherited current-application constructor owner: {name}"
    unless fullEnv.header.moduleNames[idx.toNat]! == packetOwner do
      throwError m!"Wrong inherited current-application constructor owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing inherited current-application constructor info: {name}"
    unless kindOf info == "constructor" do
      throwError m!"Wrong inherited current-application constructor kind: {name}"
    if info.isUnsafe || info.isPartial || info.type.hasMVar ||
        info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Unsafe, partial or open inherited current-application constructor: {name}"
    let axioms ← withEnv fullEnv (collectAxioms name)
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive current-application constructor axiom: {name}: {axiomName}"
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
    logInfo m!"COMPOSITION_CURRENT_APPLICATION_INHERITED_CONSTRUCTOR {row.compress}"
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
  logInfo m!"COMPOSITION_CURRENT_APPLICATION_SUMMARY {summary.compress}"
