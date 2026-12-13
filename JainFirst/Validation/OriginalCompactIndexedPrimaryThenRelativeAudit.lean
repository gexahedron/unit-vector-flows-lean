module

public import JainFirst.Validation.OriginalCompactPaperRegularParameter
public import JainFirst.Validation.OriginalCompactPrimaryIndexedMembers
public import JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative
import all JainFirst.Validation.OriginalCompactPaperRegularParameter
import all JainFirst.Validation.OriginalCompactPrimaryIndexedMembers
import all JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative
import Lean

/-!
Audit the prospective fixed-member and relative compact selection in order.
The terminal retains the full indexed directions and the three based
regularity tests. The extra empty-stage curvature conclusion has explicit
endpoint bounds. Inspect all three origins, including private auxiliaries.
-/

open Lean Elab Command

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.OriginalCompactPaperRegularParameter,
    `JainFirst.Validation.OriginalCompactPrimaryIndexedMembers,
    `JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeParameterRegularity.exists_paper_regular_compact_parameter, `JainFirst.Validation.OriginalCompactPaperRegularParameter, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.compactFixedIndexedOneJetProper, `JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.IndexedDirection, `JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.indexed_members_residual, `JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.exists_indexed_primary_and_paper_relative, `JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative, "theorem")]
  let privateHeads : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactCompositionInverse.indexed_direction_residual, `JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.primary_smooth_window, `JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative, "theorem")]
  let sourceInstances : Array Name := #[`JainFirst.Unconditional.CompactCompositionInverse.compactFixedIndexedOneJetProper]
  let guarded : Array Name := #[`JainFirst.Unconditional.RelativeParameterRegularity.exists_paper_regular_compact_parameter,
    `JainFirst.Unconditional.CompactCompositionInverse.indexed_members_residual,
    `JainFirst.Unconditional.RelativeParameterRegularity.exists_indexed_primary_and_paper_relative]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactPaperRegularParameter, true, false),
    (`JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, true, false),
    (`JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative, true, false),
    (`JainFirst.Validation.OriginalCompactPaperRegularParameter, false, true),
    (`JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, false, true),
    (`JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.OriginalCompactPaperRegularParameter, #[
      (`JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected, true, false),
      (`JainFirst.Unconditional.CompactCompositionFrames.Outgoing, true, false),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`JainFirst.Floer.V4.PairExistence.GraphLagrangians, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsSpectral, false, true)]),
    (`JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, #[
      (`JainFirst.Unconditional.CompactCompositionInverse.Three, true, false),
      (`JainFirst.Unconditional.CompactCompositionInverse.Original, true, false),
      (`JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates, true, false)]),
    (`JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative, #[
      (`JainFirst.Validation.OriginalCompactPaperRegularParameter, true, false),
      (`JainFirst.Validation.OriginalCompactPrimaryIndexedMembers, true, false),
      (`JainFirst.Pairwise.SmallRoundTrip, true, false),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularityGlobal, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationCompactRelative, true, false),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`JainFirst.Floer.V4.PairExistence.GraphLagrangians, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsSpectral, false, true),
      (`Mathlib.Tactic.Choose, false, false),
      (`Mathlib.Tactic.Linarith, false, false),
      (`Mathlib.Analysis.Normed.Group.Constructions, false, false)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelativeAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected compact indexed primary then relative audit module or direct imports"
  unless owners.size == 3 && recordedImports.map Prod.fst == owners &&
      required.size == 5 && privateHeads.size == 2 && sourceInstances.size == 1 &&
      guarded.size == 3 && expectedAudit.size == 7 &&
      (required.filter (fun r ↦ r.2.2 == "theorem")).size == 4 &&
      (required.filter (fun r ↦ r.2.2 == "definition")).size == 1 &&
      privateHeads.all (fun r ↦ r.2.2 == "theorem") do
    throwError "Wrong compact indexed primary then relative audit manifest size, kind or origin order"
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
      throwError m!"Duplicate compact indexed primary then relative implementation module: {owner}"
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
    logInfo m!"COMPACT_INDEXED_PRIMARY_THEN_RELATIVE_IMPORTS {row.compress}"
  unless explicitEdgeCount == 23 do
    throwError "Different compact indexed primary then relative implementation import count"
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
  -- Never assume a fixed private-name ordinal. Check both the module record
  -- and the kernel origin; source names alone are not an ownership test.
  let resolvePrivate : Name → Name → CommandElabM Name := fun owner userName ↦ do
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Unknown module for private declaration {userName}: {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    let found := data.constNames.filter fun n ↦ isPrivateName n && privateToUserName n == userName
    unless found.size == 1 do
      throwError m!"Expected one private {userName} in {owner}, found {found.size}"
    let n := found[0]!
    unless actualOrigin n == some owner && fullEnv.contains n && !(publicEnv.contains n) do
      throwError m!"Private declaration absent, exported, or resolved to another owner: {n}"
    return n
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
    unless (expectedKind == "theorem" && (seenInstances.contains name || seenGuards.contains name)) ||
        (expectedKind == "definition" && name == `JainFirst.Unconditional.CompactCompositionInverse.IndexedDirection) do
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
    logInfo m!"COMPACT_INDEXED_PRIMARY_THEN_RELATIVE_PUBLIC {row.compress}"
  let mut authoredPrivate : Array Name := #[]
  for (userName, owner, expectedKind) in privateHeads do
    let name ← resolvePrivate owner userName
    unless owners.contains owner && !(authoredPrivate.contains name) &&
        kindOf (fullEnv.find? name).get! == expectedKind do
      throwError m!"Incorrect authored private head: {name}"
    authoredPrivate := authoredPrivate.push name
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("source_name", toJson userName.toString), ("kind", toJson expectedKind)]
    logInfo m!"COMPACT_INDEXED_PRIMARY_THEN_RELATIVE_PRIVATE {row.compress}"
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
    let localPrivate := privateHeads.filter (fun x ↦ x.2.1 == owner)
    let localInstances := seenInstances.filter (fun n ↦ actualOrigin n == some owner)
    let localGuards := guarded.filter (fun n ↦ actualOrigin n == some owner)
    let expectedPublic := if owner == owners[1]! then 3 else 1
    let expectedPrivate := if owner == owners[0]! then 0 else 1
    let expectedInstances := if owner == owners[1]! then 1 else 0
    unless localPublic.size == expectedPublic && localPrivate.size == expectedPrivate &&
        localGuards.size == 1 && localInstances.size == expectedInstances do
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
      -- The three selection roots introduce no kernel inductives or primitives.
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
        ("generated_or_auxiliary", toJson (!(seenPublic.contains name || authoredPrivate.contains name))),
        ("required_public", toJson (seenPublic.contains name)),
        ("source_instance", toJson (seenInstances.contains name)),
        ("authored_private", toJson (authoredPrivate.contains name)),
        ("literal_guard", toJson (guarded.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson ((hash value).toNat)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"COMPACT_INDEXED_PRIMARY_THEN_RELATIVE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson localPublic.size),
      ("generated_or_auxiliary", toJson (names.size - (localPublic.size + localPrivate.size))),
      ("required_theorems", toJson ((localPublic.filter (fun x ↦ x.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((localPublic.filter (fun x ↦ x.2.2 == "definition")).size)),
      ("source_instances", toJson localInstances.size),
      ("authored_private", toJson localPrivate.size),
      ("literal_guard_heads", toJson localGuards.size),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_INDEXED_PRIMARY_THEN_RELATIVE_ORIGIN {summary.compress}"
  for name in seenPublic ++ authoredPrivate do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for compact indexed primary then relative inputs"
  let total := Json.mkObj [
    ("modules", toJson owners.size),
    ("implementation_edges", toJson explicitEdgeCount),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson seenPublic.size),
    ("generated_or_auxiliary", toJson (allNames.size - (seenPublic.size + authoredPrivate.size))),
    ("required_theorems", toJson ((required.filter (fun r ↦ r.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun r ↦ r.2.2 == "definition")).size)),
    ("source_instances", toJson seenInstances.size),
    ("authored_private", toJson authoredPrivate.size),
    ("literal_guard_heads", toJson seenGuards.size),
    ("terminals", toJson (guarded.map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_INDEXED_PRIMARY_THEN_RELATIVE_TOTAL {total.compress}"
