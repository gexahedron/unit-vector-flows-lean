module

public import JainFirst.Validation.OriginalCompactRelativeMatchedIndex
import all JainFirst.Validation.OriginalCompactRelativeMatchedIndex
import Lean

/-!
Audit the original compact relative matched-index action: both finite
chart modes and all five row choices in the same arbitrary string.
The recorded owner must account for all kernel declarations including
private and generated bodies. Both result guards are checked exactly.
-/

open Lean Elab Command

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.OriginalCompactRelativeMatchedIndex]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeParameterRegularity.matchedBasedNeckLpFour, `JainFirst.Validation.OriginalCompactRelativeMatchedIndex, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.matchedBasedNeckStateNormedSpace, `JainFirst.Validation.OriginalCompactRelativeMatchedIndex, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.BasedFiniteLevel, `JainFirst.Validation.OriginalCompactRelativeMatchedIndex, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.represents_based_finite, `JainFirst.Validation.OriginalCompactRelativeMatchedIndex, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.compact_relative_matched_index, `JainFirst.Validation.OriginalCompactRelativeMatchedIndex, "theorem")]
  let sourceInstances : Array Name := #[`JainFirst.Unconditional.RelativeParameterRegularity.matchedBasedNeckLpFour,
    `JainFirst.Unconditional.RelativeParameterRegularity.matchedBasedNeckStateNormedSpace]
  let guarded : Array Name := #[`JainFirst.Unconditional.RelativeParameterRegularity.represents_based_finite,
    `JainFirst.Unconditional.RelativeParameterRegularity.compact_relative_matched_index]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactRelativeMatchedIndex, true, false),
    (`JainFirst.Validation.OriginalCompactRelativeMatchedIndex, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.OriginalCompactRelativeMatchedIndex, #[
      (`JainFirst.Validation.OriginalCompactFiniteNeckCertifiedHasIndex, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference, true, false),
      (`JainFirst.Unconditional.FixedContinuationChain.CompactRepresentative, true, false),
      (`JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery, true, false),
      (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class, true, false),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected, true, false),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, true, false),
      (`JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, true, false),
      (`JainFirst.Unconditional.FixedContinuationChain.CompactChain, true, false),
      (`JainFirst.Unconditional.CompactCompositionInverse.Weights, true, false),
      (`JainFirst.Validation.OriginalCompactHeldTorusMeasuredRow, false, true),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`JainFirst.Floer.V4.PairExistence.GraphLagrangians, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsSpectral, false, true),
      (`JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, false, true),
      (`JainFirst.Floer.SignedSquareClassCore, false, true),
      (`JainFirst.Pairwise.StageBraneGeometry, false, true),
      (`JainFirst.Floer.V4.PairExistence.SpatialStripTube, false, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients, false, true),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout, false, true),
      (`JainFirst.Analysis.BoundedOpenComposition, false, true),
      (`JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateJet, false, true)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalCompactRelativeMatchedIndexAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected compact relative matched index audit module or direct imports"
  unless owners.size == 1 && recordedImports.map Prod.fst == owners &&
      required.size == 5 && sourceInstances.size == 2 && guarded.size == 2 &&
      (required.filter (fun r ↦ r.2.2 == "theorem")).size == 3 &&
      (required.filter (fun r ↦ r.2.2 == "definition")).size == 2 do
    throwError "Wrong compact relative matched index audit manifest size, kind or origin order"
  let mut seenInstances : Array Name := #[]
  for name in sourceInstances do
    if seenInstances.contains name || guarded.contains name ||
        !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate, guarded or unbound source instance: {name}"
    seenInstances := seenInstances.push name
  let mut seenGuards : Array Name := #[]
  for name in guarded do
    if seenGuards.contains name || !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate or unbound source guard: {name}"
    seenGuards := seenGuards.push name
  let mut seenOwners : Array Name := #[]
  let mut explicitEdgeCount := 0
  for (owner, expected) in recordedImports do
    if seenOwners.contains owner then
      throwError m!"Duplicate compact relative matched index implementation module: {owner}"
    seenOwners := seenOwners.push owner
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Missing implementation module: {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    let effective := fullEnv.header.modules[idx.toNat]!
    unless effective.module == owner && effective.isExported && effective.importAll &&
        effective.hasData && data.isModule && directEdgeRows data.imports == expected &&
        !(data.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
      throwError m!"Missing public/import-all data or incorrect direct ancestry: {owner}"
    explicitEdgeCount := explicitEdgeCount + expected.size
    let row := Json.mkObj [("module", toJson owner.toString),
      ("imports", toJson (expected.map (fun i ↦ Json.mkObj [
        ("module", toJson i.1.toString), ("public", toJson i.2.1), ("all", toJson i.2.2)])))]
    logInfo m!"COMPACT_RELATIVE_MATCHED_INDEX_IMPORTS {row.compress}"
  unless explicitEdgeCount == 26 do
    throwError "Different compact relative matched index implementation import count"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let closedExpr : Expr → Bool := fun e ↦
    !(e.hasMVar || e.hasFVar || e.hasLooseBVars)
  let actualOrigin : Name → Option Name := fun name ↦
    (fullEnv.getModuleIdxFor? name).map (fun idx ↦ fullEnv.header.moduleNames[idx.toNat]!)
  let render : Expr → CommandElabM String := fun e ↦ liftTermElabM do
    withOptions (fun opts =>
      let opts := opts.setBool `pp.deepTerms true
      let opts := opts.set `pp.maxSteps (1000000 : Nat)
      let opts := opts.setBool `pp.proofs true
      let opts := opts.setBool `pp.funBinderTypes true
      opts.setBool `pp.letVarTypes true) do
      return (← Meta.ppExpr e).pretty (width := 1000000)
  let mut seenPublic : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenPublic.contains name || isPrivateName name then
      throwError m!"Duplicate or private required public head: {name}"
    seenPublic := seenPublic.push name
    unless owners.contains owner && actualOrigin name == some owner && publicEnv.contains name do
      throwError m!"Wrong owner or missing public export: {name}"
    let some info := fullEnv.find? name |
      throwError m!"Missing full declaration: {name}"
    unless kindOf info == expectedKind && closedExpr info.type do
      throwError m!"Wrong kind or open type: {name}"
    unless seenInstances.contains name || seenGuards.contains name ||
        (name == `JainFirst.Unconditional.RelativeParameterRegularity.BasedFiniteLevel && expectedKind == "definition") do
      throwError m!"Missing role for required declaration: {name}"
    let some exported := publicEnv.find? name |
      throwError m!"Missing exported type: {name}"
    unless exported.type == info.type && exported.levelParams == info.levelParams do
      throwError m!"Exported type differs from the original type: {name}"
    let signature ← render info.type
    if signature.contains '⋯' then
      throwError m!"Incomplete signature rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("source_instance", toJson (seenInstances.contains name)),
      ("literal_guard", toJson (seenGuards.contains name)),
      ("kind", toJson expectedKind), ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)), ("type", toJson signature)]
    logInfo m!"COMPACT_RELATIVE_MATCHED_INDEX_PUBLIC {row.compress}"
  -- Independently compare the complete per-owner kernel table with the
  -- effective environment. A name coalesced with an unrelated origin is
  -- not silently deducted from these files' inventories.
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
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Unexpected missing owner {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    unless !names.isEmpty && names == data.constNames.qsort Name.quickLt &&
        data.constNames == data.constants.map (fun info ↦ info.name) do
      throwError m!"Incomplete or multiply owned implementation census: {owner}"
    let localPublic := required.filter (fun x ↦ x.2.1 == owner)
    let localGuards := guarded.filter (fun n ↦ actualOrigin n == some owner)
    let localInstances := seenInstances.filter (fun n ↦ actualOrigin n == some owner)
    unless localPublic.size == 5 && localInstances.size == 2 && localGuards.size == 2 do
      throwError m!"Wrong distribution of authored heads or literal guards for {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name || actualOrigin name != some owner then
        throwError m!"Duplicate or foreign declaration in {owner}: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name |
        throwError m!"Missing declaration from full environment: {name}"
      if kindOf info == "axiom" || info.isUnsafe || info.isPartial || !(closedExpr info.type) then
        throwError m!"New axiom, unsafe or partial declaration, or open declaration type: {name}"
      -- The implementation root introduces no kernel inductives or primitives.
      -- Fail closed instead of silently bypassing any reduction rules.
      unless kindOf info == "theorem" || kindOf info == "definition" || kindOf info == "opaque" do
        throwError m!"Unexpected primitive or inductive declaration: {name}"
      let some value := info.value? (allowOpaque := true) |
        throwError m!"Missing body in full inspection of proof, definition or opaque: {name}"
      unless closedExpr value do
        throwError m!"Open declaration body: {name}"
      let axioms ← collectAxioms name
      -- The source checks printed order; additionally enforce exact
      -- Std3 use for each guarded theorem and a subset at every other head.
      if guarded.contains name then
        unless axioms.size == allowed.size && allowed.all (fun ax ↦ axioms.contains ax) do
          throwError m!"Guarded head does not use exactly the three expected axioms: {name}"
      for ax in axioms do
        unless allowed.contains ax do
          throwError m!"Unexpected recursive axiom {ax} at {name}"
        unless moduleAxioms.contains ax do
          moduleAxioms := moduleAxioms.push ax
        unless observedAxioms.contains ax do
          observedAxioms := observedAxioms.push ax
      let row := Json.mkObj [
        ("name", toJson name.toString), ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)), ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenPublic.contains name)),
        ("authored_private", toJson false),
        ("source_instance", toJson (seenInstances.contains name)),
        ("literal_guard", toJson (guarded.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson ((hash value).toNat)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"COMPACT_RELATIVE_MATCHED_INDEX_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson localPublic.size),
      ("required_theorems", toJson ((localPublic.filter (fun x ↦ x.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((localPublic.filter (fun x ↦ x.2.2 == "definition")).size)),
      ("authored_private", toJson (0 : Nat)),
      ("source_instances", toJson localInstances.size),
      ("literal_guard_heads", toJson localGuards.size),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_RELATIVE_MATCHED_INDEX_ORIGIN {summary.compress}"
  for name in seenPublic do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for the compact relative matched index application"
  let total := Json.mkObj [
    ("modules", toJson owners.size),
    ("implementation_edges", toJson explicitEdgeCount),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson seenPublic.size),
    ("required_theorems", toJson ((required.filter (fun r ↦ r.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun r ↦ r.2.2 == "definition")).size)),
    ("authored_private", toJson (0 : Nat)),
    ("source_instances", toJson seenInstances.size),
    ("literal_guard_heads", toJson seenGuards.size),
    ("terminals", toJson (guarded.map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_RELATIVE_MATCHED_INDEX_TOTAL {total.compress}"
