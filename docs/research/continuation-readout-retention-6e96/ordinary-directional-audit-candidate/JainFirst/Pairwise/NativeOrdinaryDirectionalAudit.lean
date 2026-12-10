module

public import JainFirst.Pairwise.NativeOrdinaryCertifiedReference
import all JainFirst.Pairwise.NativeOrdinaryCertifiedReference
public import JainFirst.Pairwise.NativeOrdinaryCentredFrameMaps
import all JainFirst.Pairwise.NativeOrdinaryCentredFrameMaps
public import JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy
import all JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy
public import JainFirst.Pairwise.NativeOrdinaryOriginalDirectional
import all JainFirst.Pairwise.NativeOrdinaryOriginalDirectional
import Lean

/-!
# Actual-origin audit of the original ordinary directional inverse package

UNCOMPILED AUDIT CANDIDATE.

The four implementation owners provide nine public theorem contracts and
one private helper theorem. Every compiler-origin declaration is checked,
including generated and private constants. Ownership comes from Lean's
environment, not a namespace prefix. Closed stored bodies, recursor rules,
safety and recursive axioms are checked by the unchanged reviewed engine.

The complete types of every named contract are rendered. This package
contains no named definition body or structure contract. Actual generated
declaration totals are discovered by the compiler rather than guessed.
No compilation or audit execution is asserted by saving this file.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeOrdinaryCertifiedReference,
    `JainFirst.Pairwise.NativeOrdinaryCentredFrameMaps,
    `JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy,
    `JainFirst.Pairwise.NativeOrdinaryOriginalDirectional]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_certifiedOrdinary_referenceSection, `JainFirst.Pairwise.NativeOrdinaryCertifiedReference, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.centredOrdinary_frameChange_memLp, `JainFirst.Pairwise.NativeOrdinaryCentredFrameMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_centredOrdinary_frameMaps, `JainFirst.Pairwise.NativeOrdinaryCentredFrameMaps, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.centredOrdinary_coefficientFirstJet_intertwines, `JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.centredOrdinary_directionalSymbol_intertwines, `JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_centredOrdinary_directionalConjugacy, `JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.isFredholm_centredOrdinary_directional_transfer, `JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.isFredholm_originalOrdinary_directional, `JainFirst.Pairwise.NativeOrdinaryOriginalDirectional, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_originalOrdinary_directional_rightInverse, `JainFirst.Pairwise.NativeOrdinaryOriginalDirectional, "theorem")]
  let contractDefinitions : Array Name := #[]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.centredOrdinary_compactDomain, `JainFirst.Pairwise.NativeOrdinaryCentredFrameMaps, "theorem")]
  let privateContractDefinitions : Array Name := #[]
  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[]
  unless owners.size == 4 && required.size == 9 && contractDefinitions.size == 0 &&
      requiredPrivate.size == 1 && privateContractDefinitions.size == 0 &&
      structureContracts.size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 9 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 1 do
    throwError "Ordinary directional source inventory changed"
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
      throwError m!"Open ordinary-directional {part}: {name}"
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
      throwError m!"Incomplete ordinary-directional {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete ordinary-directional {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Ordinary-directional contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Ordinary-directional contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Ordinary-directional contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Ordinary-directional contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Ordinary-directional contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Ordinary-directional contract is not a public head: {name}"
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
    logInfo m!"ORDINARY_DIRECTIONAL_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Ordinary-directional body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"ORDINARY_DIRECTIONAL_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary-directional implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary-directional implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary-directional owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary-directional owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Ordinary-directional owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the four-module ordinary directional audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Ordinary-directional public body contract is absent from inventory: {contractName}"
  for contractName in privateContractDefinitions do
    unless requiredPrivate.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Ordinary-directional private body contract is absent from inventory: {contractName}"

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
      throwError m!"Duplicate ordinary-directional required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated ordinary-directional public body inventory"

  let mut seenStructures : Array Name := #[]
  let mut structuralNames : Array Name := #[]
  let mut constructorCount := 0
  let mut directFieldCount := 0
  for (structureName, owner, expectedFields, expectedParents) in structureContracts do
    if seenStructures.contains structureName then
      throwError m!"Duplicate ordinary-directional structure contract: {structureName}"
    seenStructures := seenStructures.push structureName
    unless required.any (fun row ↦ row.1 == structureName && row.2.1 == owner && row.2.2 == "inductive") do
      throwError m!"Ordinary-directional structure is absent from public inventory: {structureName}"
    let some structureInfo := getStructureInfo? fullEnv structureName
      | throwError m!"Ordinary-directional inductive lacks registered structure metadata: {structureName}"
    unless structureInfo.structName == structureName && structureInfo.fieldNames == expectedFields &&
        structureInfo.fieldInfo.size == expectedFields.size do
      throwError m!"Ordinary-directional direct structure fields changed: {structureName}"
    unless structureInfo.parentInfo.map (fun p ↦ p.structName) == expectedParents do
      throwError m!"Ordinary-directional structure parents changed: {structureName}"
    let structureConstant ← checkedInfo structureName owner "inductive" true
    let .inductInfo inductiveValue := structureConstant
      | throwError m!"Ordinary-directional structure is not an inductive: {structureName}"
    let constructorName := structureName ++ `mk
    unless inductiveValue.ctors == [constructorName] do
      throwError m!"Ordinary-directional structure constructor inventory changed: {structureName}"
    let constructorConstant ← checkedInfo constructorName owner "constructor" true
    let .ctorInfo ctorValue := constructorConstant
      | throwError m!"Ordinary-directional constructor has the wrong kind: {constructorName}"
    unless ctorValue.induct == structureName && ctorValue.numFields == expectedFields.size do
      throwError m!"Ordinary-directional constructor belongs to a different structure or field inventory: {constructorName}"
    if structuralNames.contains constructorName then
      throwError m!"Ordinary-directional structural declaration counted twice: {constructorName}"
    structuralNames := structuralNames.push constructorName
    constructorCount := constructorCount + 1
    emitType "STRUCTURE_CTOR" constructorName owner constructorConstant [
      ("structure", toJson structureName.toString),
      ("parameter_count", toJson ctorValue.numParams),
      ("field_count", toJson ctorValue.numFields)]
    let mut parentRows : Array Json := #[]
    for parent in structureInfo.parentInfo do
      unless parent.subobject do
        throwError m!"Ordinary-directional expected an embedded structure parent: {structureName}"
      unless structureInfo.fieldInfo.any (fun field ↦
          field.projFn == parent.projFn && field.subobject? == some parent.structName) do
        throwError m!"Ordinary-directional parent does not match a direct subobject field: {structureName}"
      parentRows := parentRows.push (Json.mkObj [
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("subobject", toJson parent.subobject)])
    for fieldName in structureInfo.fieldNames do
      let some field := getFieldInfo? fullEnv structureName fieldName
        | throwError m!"Missing ordinary-directional direct field metadata: {structureName}.{fieldName}"
      unless field.projFn == structureName ++ fieldName do
        throwError m!"Ordinary-directional direct projection name changed: {structureName}.{fieldName}"
      if let some parentName := field.subobject? then
        unless expectedParents.contains parentName do
          throwError m!"Ordinary-directional unexpected embedded parent field: {field.projFn}"
      let fieldConstant ← checkedInfo field.projFn owner "definition" true
      if structuralNames.contains field.projFn then
        throwError m!"Ordinary-directional structural declaration counted twice: {field.projFn}"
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
    logInfo m!"ORDINARY_DIRECTIONAL_STRUCTURE {structureRow.compress}"
  unless constructorCount == 0 && directFieldCount == 0 && structuralNames.size == 0 do
    throwError "Ordinary-directional structure constructor/field totals changed"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  let mut printedPrivateBodies : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  -- The centred compact-domain helper is not required in other owners.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate ordinary-directional private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Ordinary-directional private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous ordinary-directional private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Ordinary-directional private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
    if privateContractDefinitions.contains userName then
      emitBody name owner info [("user_name", toJson userName.toString)]
      printedPrivateBodies := printedPrivateBodies.push name
  unless printedPrivateBodies.size == privateContractDefinitions.size do
    throwError "Incomplete or duplicated ordinary-directional private body inventory"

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
      throwError m!"Incomplete ordinary-directional actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Ordinary-directional actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Ordinary-directional actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the ordinary directional package: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial ordinary-directional declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing ordinary-directional stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary-directional axiom in {name}: {axiomName}"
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
      logInfo m!"ORDINARY_DIRECTIONAL_AXIOMS {row.compress}"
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
    logInfo m!"ORDINARY_DIRECTIONAL_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate ++ structuralNames do
    unless allNames.contains name do
      throwError m!"Ordinary-directional printed contract was omitted from the exhaustive scan: {name}"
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
  logInfo m!"ORDINARY_DIRECTIONAL_TOTAL {summary.compress}"
