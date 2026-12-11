module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction
public import JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm
public import JainFirst.Pairwise.NativeCompactAutonomousEndpointTargets
public import JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto
import all JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction
import all JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm
import all JainFirst.Pairwise.NativeCompactAutonomousEndpointTargets
import all JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto
import Lean

/-!
# Actual-origin audit of the initially retained autonomous target

The four implementation owners have twenty-one public contracts: eighteen
theorems (including three named Fact instances) and three definitions.
Fifteen private contracts comprise nine theorems and six named NormedSpace
definitions. All nine explicit definition bodies are rendered in full.
The nine named source-local instances have explicit type/kind/owner contracts;
twenty proof-local class bindings and every actual generated declaration
remain exhaustively checked without forecasting names or counts.

The contracts retain the original weight, datum, full branes and chords,
physical solution and source C/x.  One retained P supplies the constructed
target realization, exact completed-operator equality and Fredholmness.
The same packet receives onto from the accepted autonomous bridge.
No already selected breaking-frame target is replaced by this result.

Only inventories, record tags, diagnostics and descriptive comments are
specialized from the accepted exhaustive component audit.  This source
does not create caller assumptions or imply compilation, source closure,
receipt acceptance, arbitrary fixed-target adoption or action closure.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, `JainFirst.Pairwise.NativeCompactAutonomousEndpointTargets, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "definition"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius_region, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius_region_subset, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius_core_subset, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius_map_eq, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius_frame_eq, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius_fullBoundedValue, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius_spatialLinearization, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.RetainedAutonomousTargetAt, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "definition"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_originalAutonomousRetainedPacket, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_originalAutonomousSectionRealized_fredholm, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_selectedCompactAutonomousRetainedTarget, `JainFirst.Pairwise.NativeCompactAutonomousEndpointTargets, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_originalHeightAutonomousRetainedTarget, `JainFirst.Pairwise.NativeCompactAutonomousEndpointTargets, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_originalFinalAutonomousRetainedTarget, `JainFirst.Pairwise.NativeCompactAutonomousEndpointTargets, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.RetainedAutonomousOntoTargetAt, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "definition"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_selectedCompactAutonomousRetainedOntoTarget, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_originalHeightAutonomousRetainedOntoTarget, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_originalFinalAutonomousRetainedOntoTarget, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.radiusRestrictionFactFour, `JainFirst.Floer.V4.PairExistence.SpatialStripTubeRadiusRestriction, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousFactFour, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousOntoFactFour, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "theorem")]
  let contractDefinitions : Array Name := #[`JainFirst.NativeInterface.V2.SpatialStripTube.withSmallerRadius, `JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.RetainedAutonomousTargetAt, `JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.RetainedAutonomousOntoTargetAt]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.continuationResidual_ofStripData, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.withSmallerRadius_continuationCoefficients, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.withSmallerRadius_frameNorm, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.restrictedAutonomousResidual, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.restrictedAutonomousTangents, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.restrictedAutonomousRealization_of_clauses, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_restrictedAutonomousFrameNorm, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_restrictedAutonomousRealization, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousTarget_onto_of_originalHeight, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "theorem"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousJetNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "definition"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousJetFibreNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "definition"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousStateNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm, "definition"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousOntoJetNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "definition"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousOntoJetFibreNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "definition"),
    (`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousOntoStateNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedOnto, "definition")]
  let privateContractDefinitions : Array Name := #[`JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousJetNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousJetFibreNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousStateNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousOntoJetNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousOntoJetFibreNormedSpace, `JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.retainedAutonomousOntoStateNormedSpace]
  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[]
  unless owners.size == 4 && required.size == 21 && contractDefinitions.size == 3 &&
      requiredPrivate.size == 15 && privateContractDefinitions.size == 6 &&
      structureContracts.size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 18 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 3 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 9 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "definition")).size == 6 do
    throwError "Autonomous retained-target source inventory changed"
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
      throwError m!"Open autonomous-retained-target {part}: {name}"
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
      throwError m!"Incomplete autonomous-retained-target {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete autonomous-retained-target {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Autonomous-retained-target contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Autonomous-retained-target contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Autonomous-retained-target contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Autonomous-retained-target contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Autonomous-retained-target contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Autonomous-retained-target contract is not a public head: {name}"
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
    logInfo m!"AUTONOMOUS_RETAINED_TARGET_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Autonomous-retained-target body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"AUTONOMOUS_RETAINED_TARGET_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate autonomous-retained-target implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing autonomous-retained-target implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Autonomous-retained-target owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Autonomous-retained-target owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Autonomous-retained-target owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the four-owner autonomous retained-target audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Autonomous-retained-target public body contract is absent from inventory: {contractName}"
  for contractName in privateContractDefinitions do
    unless requiredPrivate.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Autonomous-retained-target private body contract is absent from inventory: {contractName}"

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
      throwError m!"Duplicate autonomous-retained-target required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated autonomous-retained-target public body inventory"

  let mut seenStructures : Array Name := #[]
  let mut structuralNames : Array Name := #[]
  let mut constructorCount := 0
  let mut directFieldCount := 0
  for (structureName, owner, expectedFields, expectedParents) in structureContracts do
    if seenStructures.contains structureName then
      throwError m!"Duplicate autonomous-retained-target structure contract: {structureName}"
    seenStructures := seenStructures.push structureName
    unless required.any (fun row ↦ row.1 == structureName && row.2.1 == owner && row.2.2 == "inductive") do
      throwError m!"Autonomous-retained-target structure is absent from public inventory: {structureName}"
    let some structureInfo := getStructureInfo? fullEnv structureName
      | throwError m!"Autonomous-retained-target inductive lacks registered structure metadata: {structureName}"
    unless structureInfo.structName == structureName && structureInfo.fieldNames == expectedFields &&
        structureInfo.fieldInfo.size == expectedFields.size do
      throwError m!"Autonomous-retained-target direct structure fields changed: {structureName}"
    unless structureInfo.parentInfo.map (fun p ↦ p.structName) == expectedParents do
      throwError m!"Autonomous-retained-target structure parents changed: {structureName}"
    let structureConstant ← checkedInfo structureName owner "inductive" true
    let .inductInfo inductiveValue := structureConstant
      | throwError m!"Autonomous-retained-target structure is not an inductive: {structureName}"
    let constructorName := structureName ++ `mk
    unless inductiveValue.ctors == [constructorName] do
      throwError m!"Autonomous-retained-target structure constructor inventory changed: {structureName}"
    let constructorConstant ← checkedInfo constructorName owner "constructor" true
    let .ctorInfo ctorValue := constructorConstant
      | throwError m!"Autonomous-retained-target constructor has the wrong kind: {constructorName}"
    unless ctorValue.induct == structureName && ctorValue.numFields == expectedFields.size do
      throwError m!"Autonomous-retained-target constructor belongs to a different structure or field inventory: {constructorName}"
    if structuralNames.contains constructorName then
      throwError m!"Autonomous-retained-target structural declaration counted twice: {constructorName}"
    structuralNames := structuralNames.push constructorName
    constructorCount := constructorCount + 1
    emitType "STRUCTURE_CTOR" constructorName owner constructorConstant [
      ("structure", toJson structureName.toString),
      ("parameter_count", toJson ctorValue.numParams),
      ("field_count", toJson ctorValue.numFields)]
    let mut parentRows : Array Json := #[]
    for parent in structureInfo.parentInfo do
      unless parent.subobject do
        throwError m!"Autonomous-retained-target expected an embedded structure parent: {structureName}"
      unless structureInfo.fieldInfo.any (fun field ↦
          field.projFn == parent.projFn && field.subobject? == some parent.structName) do
        throwError m!"Autonomous-retained-target parent does not match a direct subobject field: {structureName}"
      parentRows := parentRows.push (Json.mkObj [
        ("structure", toJson parent.structName.toString),
        ("projection", toJson parent.projFn.toString),
        ("subobject", toJson parent.subobject)])
    for fieldName in structureInfo.fieldNames do
      let some field := getFieldInfo? fullEnv structureName fieldName
        | throwError m!"Missing autonomous-retained-target direct field metadata: {structureName}.{fieldName}"
      unless field.projFn == structureName ++ fieldName do
        throwError m!"Autonomous-retained-target direct projection name changed: {structureName}.{fieldName}"
      if let some parentName := field.subobject? then
        unless expectedParents.contains parentName do
          throwError m!"Autonomous-retained-target unexpected embedded parent field: {field.projFn}"
      let fieldConstant ← checkedInfo field.projFn owner "definition" true
      if structuralNames.contains field.projFn then
        throwError m!"Autonomous-retained-target structural declaration counted twice: {field.projFn}"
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
    logInfo m!"AUTONOMOUS_RETAINED_TARGET_STRUCTURE {structureRow.compress}"
  unless constructorCount == 0 && directFieldCount == 0 && structuralNames.size == 0 do
    throwError "Autonomous-retained-target structure constructor/field totals changed"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  let mut printedPrivateBodies : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  -- Nine explicit private theorem contracts; generated origins are still exhaustive.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate autonomous-retained-target private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Autonomous-retained-target private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous autonomous-retained-target private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Autonomous-retained-target private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
    if privateContractDefinitions.contains userName then
      emitBody name owner info [("user_name", toJson userName.toString)]
      printedPrivateBodies := printedPrivateBodies.push name
  unless printedPrivateBodies.size == privateContractDefinitions.size do
    throwError "Incomplete or duplicated autonomous-retained-target private body inventory"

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
      throwError m!"Incomplete autonomous-retained-target actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Autonomous-retained-target actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Autonomous-retained-target actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the autonomous retained-target package: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial autonomous-retained-target declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing autonomous-retained-target stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive autonomous-retained-target axiom in {name}: {axiomName}"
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
      logInfo m!"AUTONOMOUS_RETAINED_TARGET_AXIOMS {row.compress}"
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
    logInfo m!"AUTONOMOUS_RETAINED_TARGET_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate ++ structuralNames do
    unless allNames.contains name do
      throwError m!"Autonomous-retained-target printed contract was omitted from the exhaustive scan: {name}"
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
  logInfo m!"AUTONOMOUS_RETAINED_TARGET_TOTAL {summary.compress}"
