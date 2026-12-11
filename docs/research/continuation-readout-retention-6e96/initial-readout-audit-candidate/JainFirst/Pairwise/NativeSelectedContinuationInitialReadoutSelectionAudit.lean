module

public import JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutResidual
public import JainFirst.Pairwise.NativeSelectedContinuationOrdinaryReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationCompactReadoutCasesSelection
public import JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationIncomingToOrdinaryReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection
import all JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutResidual
import all JainFirst.Pairwise.NativeSelectedContinuationOrdinaryReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationCompactReadoutCasesSelection
import all JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationIncomingToOrdinaryReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection
import Lean

/-!
# Actual-origin audit of all nine initial readout providers

The nine implementation owners have 36 public theorem contracts, 10 public
definition contracts with their complete bodies, and five private theorem
contracts. Every actual-origin declaration is checked, including all generated
declarations arising from local instance commands and proof-local bindings.
No generated declaration count or generated name is assumed.

The contracts retain the same original packet, positive weight, family
members, full chord paths and branes. Readout geometry is constructed before
property-preserving Sard and retained with the full C/x witness. One initial
common parameter is selected across the nine original paper cases.
The separate downstream Consumer proposal is outside this audited package.

The checker specializes only the inventory, record tags, diagnostics and one
inventory comment from the accepted original-component audit. Stored-type,
stored-body, recursor-rule and recursive-axiom guards are unchanged.
Fresh compilation and independent full-contract review remain required.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutResidual, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryReadoutSelection, `JainFirst.Pairwise.NativeSelectedContinuationCompactReadoutCasesSelection, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, `JainFirst.Pairwise.NativeSelectedContinuationIncomingToOrdinaryReadoutSelection, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToIncomingFamilyRegularWithReadout.toOrdinaryToIncomingFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_ordinaryToIncoming_initialReadoutChart, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToIncomingFamilyRegularWithReadout.exists_originalWitness, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_OrdinaryToIncomingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_paperOrdinaryToIncoming_regularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToIncomingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedCompactFamilyRegularWithReadout.toSelectedCompactFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_SelectedCompactFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToSelectedIncomingFamilyRegularWithReadout.toOrdinaryToSelectedIncomingFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedIncomingToOrdinaryFamilyRegularWithReadout.toSelectedIncomingToOrdinaryFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_OrdinaryToSelectedIncomingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_SelectedIncomingToOrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedCompactFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToSelectedIncomingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedIncomingToOrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_braneCompactContinuation_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutResidual, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedOrdinaryFixedPair_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryFamilyRegularWithReadout.toOrdinaryFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_OrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_compactTraceEndPhysical_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationCompactReadoutCasesSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_compactTraceEndFinal_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationCompactReadoutCasesSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactPhysicalFamilyRegularWithReadout.toCompactPhysicalFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactFinalFamilyRegularWithReadout.toCompactFinalFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedCompactCylindricalPhysical_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedCompactCylindricalFinal_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_CompactPhysicalFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_CompactFinalFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactPhysicalFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactFinalFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationCompactEndsReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.IncomingToOrdinaryFamilyRegularWithReadout.toIncomingToOrdinaryFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationIncomingToOrdinaryReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedIncomingToOrdinaryPhysical_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationIncomingToOrdinaryReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_IncomingToOrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationIncomingToOrdinaryReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.IncomingToOrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationIncomingToOrdinaryReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_retainedRegularChart_of_actualSpectra_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_retainedRegularChart_of_originalPacketWeight_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_residualRegular_of_originalPacketWeight_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_residualAllChords_of_originalPacketWeight_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_SelectedMovingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedMovingFamilyRegularWithReadout.toSelectedMovingFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedMovingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationMovingReadoutSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperFamilyRegularWithReadout.toPaperFamilyRegular, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_paperContinuation_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_open, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_ball, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection, "definition")]
  let contractDefinitions : Array Name := #[`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToIncomingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedCompactFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToSelectedIncomingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedIncomingToOrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactPhysicalFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactFinalFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.IncomingToOrdinaryFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedMovingFamilyRegularWithReadout, `JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperFamilyRegularWithReadout]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.ordinaryIncoming_initial_namedChart, `JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedCompact_initialResidual, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_selectedCompactFixedPair_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_ordinaryToSelectedIncomingFixedPair_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_selectedIncomingToOrdinaryFixedPair_regular_withReadoutGeometry, `JainFirst.Pairwise.NativeSelectedContinuationSelectedCompactReadoutSelection, "theorem")]
  let privateContractDefinitions : Array Name := #[]
  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[]
  unless owners.size == 9 && required.size == 46 && contractDefinitions.size == 10 &&
      requiredPrivate.size == 5 && privateContractDefinitions.size == 0 &&
      structureContracts.size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 36 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 10 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 5 do
    throwError "Initial readout selection source inventory changed"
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
      throwError m!"Open initial-readout {part}: {name}"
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
      throwError m!"Incomplete initial-readout {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete initial-readout {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Initial-readout contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Initial-readout contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Initial-readout contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Initial-readout contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Initial-readout contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Initial-readout contract is not a public head: {name}"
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
    logInfo m!"INITIAL_READOUT_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Initial-readout body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"INITIAL_READOUT_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate initial-readout implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing initial-readout implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Initial-readout owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Initial-readout owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Initial-readout owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the nine-owner initial readout selection audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Initial-readout public body contract is absent from inventory: {contractName}"
  for contractName in privateContractDefinitions do
    unless requiredPrivate.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Initial-readout private body contract is absent from inventory: {contractName}"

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
      throwError m!"Duplicate initial-readout required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated initial-readout public body inventory"

  let mut seenStructures : Array Name := #[]
  let mut structuralNames : Array Name := #[]
  let mut constructorCount := 0
  let mut directFieldCount := 0
  for (structureName, owner, expectedFields, expectedParents) in structureContracts do
    if seenStructures.contains structureName then
      throwError m!"Duplicate initial-readout structure contract: {structureName}"
    seenStructures := seenStructures.push structureName
    unless required.any (fun row ↦ row.1 == structureName && row.2.1 == owner && row.2.2 == "inductive") do
      throwError m!"Initial-readout structure is absent from public inventory: {structureName}"
    let some structureInfo := getStructureInfo? fullEnv structureName
      | throwError m!"Initial-readout inductive lacks registered structure metadata: {structureName}"
    unless structureInfo.structName == structureName && structureInfo.fieldNames == expectedFields &&
        structureInfo.fieldInfo.size == expectedFields.size do
      throwError m!"Initial-readout direct structure fields changed: {structureName}"
    unless structureInfo.parentInfo.map (fun p ↦ p.structName) == expectedParents do
      throwError m!"Initial-readout structure parents changed: {structureName}"
    let structureConstant ← checkedInfo structureName owner "inductive" true
    let .inductInfo inductiveValue := structureConstant
      | throwError m!"Initial-readout structure is not an inductive: {structureName}"
    let constructorName := structureName ++ `mk
    unless inductiveValue.ctors == [constructorName] do
      throwError m!"Initial-readout structure constructor inventory changed: {structureName}"
    let constructorConstant ← checkedInfo constructorName owner "constructor" true
    let .ctorInfo ctorValue := constructorConstant
      | throwError m!"Initial-readout constructor has the wrong kind: {constructorName}"
    unless ctorValue.induct == structureName && ctorValue.numFields == expectedFields.size do
      throwError m!"Initial-readout constructor belongs to a different structure or field inventory: {constructorName}"
    if structuralNames.contains constructorName then
      throwError m!"Initial-readout structural declaration counted twice: {constructorName}"
    structuralNames := structuralNames.push constructorName
    constructorCount := constructorCount + 1
    emitType "STRUCTURE_CTOR" constructorName owner constructorConstant [
      ("structure", toJson structureName.toString),
      ("parameter_count", toJson ctorValue.numParams),
      ("field_count", toJson ctorValue.numFields)]
    let mut parentRows : Array Json := #[]
    for parent in structureInfo.parentInfo do
      unless parent.subobject do
        throwError m!"Initial-readout expected an embedded structure parent: {structureName}"
      unless structureInfo.fieldInfo.any (fun field ↦
          field.projFn == parent.projFn && field.subobject? == some parent.structName) do
        throwError m!"Initial-readout parent does not match a direct subobject field: {structureName}"
      parentRows := parentRows.push (Json.mkObj [
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("subobject", toJson parent.subobject)])
    for fieldName in structureInfo.fieldNames do
      let some field := getFieldInfo? fullEnv structureName fieldName
        | throwError m!"Missing initial-readout direct field metadata: {structureName}.{fieldName}"
      unless field.projFn == structureName ++ fieldName do
        throwError m!"Initial-readout direct projection name changed: {structureName}.{fieldName}"
      if let some parentName := field.subobject? then
        unless expectedParents.contains parentName do
          throwError m!"Initial-readout unexpected embedded parent field: {field.projFn}"
      let fieldConstant ← checkedInfo field.projFn owner "definition" true
      if structuralNames.contains field.projFn then
        throwError m!"Initial-readout structural declaration counted twice: {field.projFn}"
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
    logInfo m!"INITIAL_READOUT_STRUCTURE {structureRow.compress}"
  unless constructorCount == 0 && directFieldCount == 0 && structuralNames.size == 0 do
    throwError "Initial-readout structure constructor/field totals changed"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  let mut printedPrivateBodies : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  -- The five explicit private helper contracts supplement the exhaustive generated-origin scan.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate initial-readout private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Initial-readout private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous initial-readout private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Initial-readout private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
    if privateContractDefinitions.contains userName then
      emitBody name owner info [("user_name", toJson userName.toString)]
      printedPrivateBodies := printedPrivateBodies.push name
  unless printedPrivateBodies.size == privateContractDefinitions.size do
    throwError "Incomplete or duplicated initial-readout private body inventory"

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
      throwError m!"Incomplete initial-readout actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Initial-readout actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Initial-readout actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the initial readout selection package: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial initial-readout declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing initial-readout stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive initial-readout axiom in {name}: {axiomName}"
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
      logInfo m!"INITIAL_READOUT_AXIOMS {row.compress}"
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
    logInfo m!"INITIAL_READOUT_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate ++ structuralNames do
    unless allNames.contains name do
      throwError m!"Initial-readout printed contract was omitted from the exhaustive scan: {name}"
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
  logInfo m!"INITIAL_READOUT_TOTAL {summary.compress}"
