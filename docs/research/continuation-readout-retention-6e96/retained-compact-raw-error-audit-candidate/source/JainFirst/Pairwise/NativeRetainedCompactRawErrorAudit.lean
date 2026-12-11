module

public import JainFirst.Pairwise.NativeRetainedCompactReadoutUniform
public import JainFirst.Pairwise.NativeRetainedCompactRawJetError
public import JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError
public import JainFirst.Pairwise.NativeRetainedCompactHalfStripRawError
public import JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient
import all JainFirst.Pairwise.NativeRetainedCompactReadoutUniform
import all JainFirst.Pairwise.NativeRetainedCompactRawJetError
import all JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError
import all JainFirst.Pairwise.NativeRetainedCompactHalfStripRawError
import all JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient
import Lean

/-!
# Actual-origin audit of retained compact raw error estimates

The five unchanged implementation owners have twenty public contracts:
nine mathematical theorems, five Fact theorems, three ProperSpace theorems
and three canonical NormedSpace definitions with complete bodies. Ten
private mathematical helper theorems are also required explicitly.
All eleven named local instances and seven proof-local class bindings
remain covered by exhaustive actual-origin enumeration. Generated names
and counts are not predicted.

The owners separately retain the original readout, arbitrary Hamiltonian,
full three-slot covariance errors, both signed recovery choices and the
literal original packet's finite and completed centre coefficient. This
package does not identify independently selected packets or supply a
completed trace/cut map, phase projection or full gluing inverse.

Every full written public/private contract and definition body remains
subject to independent source and original-emitted-contract review. The
accepted closedness, owner, visibility, kind, stored-body, safety and
recursive-axiom verification engine is preserved. These research sources
still require compatible logical prerequisites and genuine compilation.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, `JainFirst.Pairwise.NativeRetainedCompactRawJetError, `JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError, `JainFirst.Pairwise.NativeRetainedCompactHalfStripRawError, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedUniformExponent, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedUniformFeatureJetProper, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompact_readout_uniform_bounds, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedRawErrorExponent, `JainFirst.Pairwise.NativeRetainedCompactRawJetError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedRawErrorFeatureJetProper, `JainFirst.Pairwise.NativeRetainedCompactRawJetError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompact_rawJet_covariance_error_bound, `JainFirst.Pairwise.NativeRetainedCompactRawJetError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPhysicalErrorExponent, `JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPhysicalErrorFeatureJetProper, `JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedCompact_preglueAmbientResidual_eq_native, `JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompact_rawJet_physical_error_bound, `JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedSignedErrorExponent, `JainFirst.Pairwise.NativeRetainedCompactHalfStripRawError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_negative_retainedCompact_halfStrip_rawError_exp, `JainFirst.Pairwise.NativeRetainedCompactHalfStripRawError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_positive_retainedCompact_halfStrip_rawError_exp, `JainFirst.Pairwise.NativeRetainedCompactHalfStripRawError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacketComparisonExponent, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacketComparisonJetNormedSpace, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacketComparisonJetFibreNormedSpace, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacketComparisonStateNormedSpace, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedCompact_packetPairFirstJet_eq_finite, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_retainedCompact_packetCentre_bound, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedCompact_packetCentre_linearization_ae, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "theorem")]
  let contractDefinitions : Array Name := #[`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacketComparisonJetNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacketComparisonJetFibreNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacketComparisonStateNormedSpace]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_uniform_compact_map_firstJet, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_uniform_reader_fibre_deriv, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_uniform_inclusion_eq, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_uniform_shifted_vertical_eq, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_uniform_shifted_reader_deriv_eq, `JainFirst.Pairwise.NativeRetainedCompactReadoutUniform, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_ambientResidual_eq_of_germ, `JainFirst.Pairwise.NativeRetainedCompactRawJetError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_readerResidual_norm_le, `JainFirst.Pairwise.NativeRetainedCompactRawJetError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_raw_covariance_norm_le, `JainFirst.Pairwise.NativeRetainedCompactRawJetError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retained_ambientResidual_zero_eq_vertical, `JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.retainedPacket_autonomous_coefficients, `JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient, "theorem")]
  let privateContractDefinitions : Array Name := #[]
  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[]
  unless owners.size == 5 && required.size == 20 && contractDefinitions.size == 3 &&
      requiredPrivate.size == 10 && privateContractDefinitions.size == 0 &&
      structureContracts.size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 17 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 3 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 10 do
    throwError "Retained compact raw-error source inventory changed"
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
      throwError m!"Open retained-compact-raw-error {part}: {name}"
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
      throwError m!"Incomplete retained-compact-raw-error {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete retained-compact-raw-error {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Retained-compact-raw-error contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Retained-compact-raw-error contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Retained-compact-raw-error contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Retained-compact-raw-error contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Retained-compact-raw-error contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Retained-compact-raw-error contract is not a public head: {name}"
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
    logInfo m!"RETAINED_COMPACT_RAW_ERROR_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Retained-compact-raw-error body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"RETAINED_COMPACT_RAW_ERROR_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate retained-compact-raw-error implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained-compact-raw-error implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained-compact-raw-error owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained-compact-raw-error owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Retained-compact-raw-error owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the five-owner retained compact raw-error audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Retained-compact-raw-error public body contract is absent from inventory: {contractName}"
  for contractName in privateContractDefinitions do
    unless requiredPrivate.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Retained-compact-raw-error private body contract is absent from inventory: {contractName}"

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
      throwError m!"Duplicate retained-compact-raw-error required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated retained-compact-raw-error public body inventory"

  let mut seenStructures : Array Name := #[]
  let mut structuralNames : Array Name := #[]
  let mut constructorCount := 0
  let mut directFieldCount := 0
  for (structureName, owner, expectedFields, expectedParents) in structureContracts do
    if seenStructures.contains structureName then
      throwError m!"Duplicate retained-compact-raw-error structure contract: {structureName}"
    seenStructures := seenStructures.push structureName
    unless required.any (fun row ↦ row.1 == structureName && row.2.1 == owner && row.2.2 == "inductive") do
      throwError m!"Retained-compact-raw-error structure is absent from public inventory: {structureName}"
    let some structureInfo := getStructureInfo? fullEnv structureName
      | throwError m!"Retained-compact-raw-error inductive lacks registered structure metadata: {structureName}"
    unless structureInfo.structName == structureName && structureInfo.fieldNames == expectedFields &&
        structureInfo.fieldInfo.size == expectedFields.size do
      throwError m!"Retained-compact-raw-error direct structure fields changed: {structureName}"
    unless structureInfo.parentInfo.map (fun p ↦ p.structName) == expectedParents do
      throwError m!"Retained-compact-raw-error structure parents changed: {structureName}"
    let structureConstant ← checkedInfo structureName owner "inductive" true
    let .inductInfo inductiveValue := structureConstant
      | throwError m!"Retained-compact-raw-error structure is not an inductive: {structureName}"
    let constructorName := structureName ++ `mk
    unless inductiveValue.ctors == [constructorName] do
      throwError m!"Retained-compact-raw-error structure constructor inventory changed: {structureName}"
    let constructorConstant ← checkedInfo constructorName owner "constructor" true
    let .ctorInfo ctorValue := constructorConstant
      | throwError m!"Retained-compact-raw-error constructor has the wrong kind: {constructorName}"
    unless ctorValue.induct == structureName && ctorValue.numFields == expectedFields.size do
      throwError m!"Retained-compact-raw-error constructor belongs to a different structure or field inventory: {constructorName}"
    if structuralNames.contains constructorName then
      throwError m!"Retained-compact-raw-error structural declaration counted twice: {constructorName}"
    structuralNames := structuralNames.push constructorName
    constructorCount := constructorCount + 1
    emitType "STRUCTURE_CTOR" constructorName owner constructorConstant [
      ("structure", toJson structureName.toString),
      ("parameter_count", toJson ctorValue.numParams),
      ("field_count", toJson ctorValue.numFields)]
    let mut parentRows : Array Json := #[]
    for parent in structureInfo.parentInfo do
      unless parent.subobject do
        throwError m!"Retained-compact-raw-error expected an embedded structure parent: {structureName}"
      unless structureInfo.fieldInfo.any (fun field ↦
          field.projFn == parent.projFn && field.subobject? == some parent.structName) do
        throwError m!"Retained-compact-raw-error parent does not match a direct subobject field: {structureName}"
      parentRows := parentRows.push (Json.mkObj [
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("subobject", toJson parent.subobject)])
    for fieldName in structureInfo.fieldNames do
      let some field := getFieldInfo? fullEnv structureName fieldName
        | throwError m!"Missing retained-compact-raw-error direct field metadata: {structureName}.{fieldName}"
      unless field.projFn == structureName ++ fieldName do
        throwError m!"Retained-compact-raw-error direct projection name changed: {structureName}.{fieldName}"
      if let some parentName := field.subobject? then
        unless expectedParents.contains parentName do
          throwError m!"Retained-compact-raw-error unexpected embedded parent field: {field.projFn}"
      let fieldConstant ← checkedInfo field.projFn owner "definition" true
      if structuralNames.contains field.projFn then
        throwError m!"Retained-compact-raw-error structural declaration counted twice: {field.projFn}"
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
    logInfo m!"RETAINED_COMPACT_RAW_ERROR_STRUCTURE {structureRow.compress}"
  unless constructorCount == 0 && directFieldCount == 0 && structuralNames.size == 0 do
    throwError "Retained-compact-raw-error structure constructor/field totals changed"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  let mut printedPrivateBodies : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  -- Every explicit private contract is required; generated origins remain exhaustive.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate retained-compact-raw-error private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Retained-compact-raw-error private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous retained-compact-raw-error private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Retained-compact-raw-error private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
    if privateContractDefinitions.contains userName then
      emitBody name owner info [("user_name", toJson userName.toString)]
      printedPrivateBodies := printedPrivateBodies.push name
  unless printedPrivateBodies.size == privateContractDefinitions.size do
    throwError "Incomplete or duplicated retained-compact-raw-error private body inventory"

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
      throwError m!"Incomplete retained-compact-raw-error actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Retained-compact-raw-error actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Retained-compact-raw-error actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the retained compact raw-error package: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial retained-compact-raw-error declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing retained-compact-raw-error stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained-compact-raw-error axiom in {name}: {axiomName}"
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
      logInfo m!"RETAINED_COMPACT_RAW_ERROR_AXIOMS {row.compress}"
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
    logInfo m!"RETAINED_COMPACT_RAW_ERROR_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate ++ structuralNames do
    unless allNames.contains name do
      throwError m!"Retained-compact-raw-error printed contract was omitted from the exhaustive scan: {name}"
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
  logInfo m!"RETAINED_COMPACT_RAW_ERROR_TOTAL {summary.compress}"
