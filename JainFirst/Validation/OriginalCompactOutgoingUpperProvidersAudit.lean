module

public import JainFirst.Validation.OriginalCompactOutgoingUpperSpectral
import all JainFirst.Validation.OriginalCompactOutgoingUpperSpectral
public import JainFirst.Validation.OriginalCompactOutgoingUpperJets
import all JainFirst.Validation.OriginalCompactOutgoingUpperJets
public import JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint
import all JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint
import Lean

/-!
Audit the three modules on the actual upper image of the retained ordinary
stage. Their endpoint reader transports gaps and signed jets at the same
weight. No selector, regularity assertion or chain comparison is included.
The full census includes private helpers and generated declarations.
-/

open Lean Elab Command

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.OriginalCompactOutgoingUpperSpectral,
    `JainFirst.Validation.OriginalCompactOutgoingUpperJets,
    `JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.endSpectralRealization_upperFrameData, `JainFirst.Validation.OriginalCompactOutgoingUpperSpectral, "theorem"),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.inverse_final_on_upper, `JainFirst.Validation.OriginalCompactOutgoingUpperJets, "theorem"),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.upperFrameData_endJets_of_ordinary_witness, `JainFirst.Validation.OriginalCompactOutgoingUpperJets, "theorem"),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_brane, `JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint, "theorem"),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_spectra_and_jets, `JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint, "theorem")]
  let privateHeads : Array (Name × Name × String) := #[
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.tangentAt_upper, `JainFirst.Validation.OriginalCompactOutgoingUpperSpectral, "theorem")]
  let guarded : Array Name := #[
    `JainFirst.Validation.OriginalCompactOutgoingUpper.endSpectralRealization_upperFrameData,
    `JainFirst.Validation.OriginalCompactOutgoingUpper.inverse_final_on_upper,
    `JainFirst.Validation.OriginalCompactOutgoingUpper.upperFrameData_endJets_of_ordinary_witness,
    `JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_brane,
    `JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_spectra_and_jets]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactOutgoingUpperSpectral, true, false),
    (`JainFirst.Validation.OriginalCompactOutgoingUpperSpectral, false, true),
    (`JainFirst.Validation.OriginalCompactOutgoingUpperJets, true, false),
    (`JainFirst.Validation.OriginalCompactOutgoingUpperJets, false, true),
    (`JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint, true, false),
    (`JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.OriginalCompactOutgoingUpperSpectral, #[
      (`JainFirst.Pairwise.UpperHamiltonianMap, true, false),
      (`JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral, true, false),
      (`JainFirst.Pairwise.UpperHamiltonianMap, false, true),
      (`JainFirst.Pairwise.UpperHamiltonianData, false, true),
      (`JainFirst.Pairwise.UpperHamiltonianChord, false, true),
      (`JainFirst.Floer.V4.Cards.GeneratorsFlow, false, true),
      (`JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral, false, true),
      (`JainFirst.NativeInterface.V2.Data, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`Mathlib.Geometry.Manifold.IsManifold.Basic, false, true),
      (`TauCeti.Geometry.Manifold.Flow.TimeDependent, false, true)]),
    (`JainFirst.Validation.OriginalCompactOutgoingUpperJets, #[
      (`JainFirst.Pairwise.UpperHamiltonianMap, true, false),
      (`JainFirst.Unconditional.ContinuationEndJets.Interfaces, true, false),
      (`JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge, true, false),
      (`JainFirst.Unconditional.ContinuationEndJets.Interfaces, false, true),
      (`JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge, false, true),
      (`JainFirst.Pairwise.UpperHamiltonianMap, false, true),
      (`JainFirst.Pairwise.UpperHamiltonianData, false, true),
      (`JainFirst.Pairwise.UpperHamiltonianChord, false, true),
      (`Mathlib.Geometry.Manifold.LocalDiffeomorph, false, true),
      (`TauCeti.Geometry.Manifold.Flow.TimeDependent, false, true),
      (`JainFirst.Pairwise.HamiltonianImageStripMaps, false, true),
      (`JainFirst.Pairwise.HamiltonianImageStripData, false, true),
      (`JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets, false, true),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.Floer.StripCore, false, true),
      (`JainFirst.Floer.StripDomain, false, true),
      (`JainFirst.Floer.V4.Cards.GeneratorsFlow, false, true),
      (`Mathlib.Geometry.Manifold.IsManifold.Basic, false, true)]),
    (`JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint, #[
      (`JainFirst.Validation.OriginalCompactOutgoingUpperSpectral, true, false),
      (`JainFirst.Validation.OriginalCompactOutgoingUpperJets, true, false),
      (`JainFirst.Pairwise.OutgoingPhysicalPair, true, false),
      (`JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases, true, false),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract, true, false),
      (`JainFirst.Pairwise.OutgoingPhysicalPair, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsLagrangian, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage, false, true),
      (`JainFirst.Pairwise.StageBraneGeometry, false, true),
      (`JainFirst.Pairwise.UpperHamiltonianChord, false, true),
      (`JainFirst.Pairwise.HamiltonianImageStripData, false, true),
      (`JainFirst.Floer.V4.PairExistence.GraphLagrangians, false, true),
      (`JainFirst.Floer.V4.Cards.Generators2Branes, false, true),
      (`JainFirst.Unconditional.ContinuationWeight.Interfaces, false, true),
      (`JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral, false, true),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract, false, true)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalCompactOutgoingUpperProvidersAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected outgoing compact upper-provider audit module or direct imports"
  unless owners.size == 3 && recordedImports.map Prod.fst == owners &&
      required.size == 5 && privateHeads.size == 1 && guarded.size == 5 &&
      required.all (fun r ↦ r.2.2 == "theorem") &&
      privateHeads.all (fun r ↦ r.2.2 == "theorem") do
    throwError "Wrong outgoing compact upper-provider audit manifest size, kind or origin order"
  let mut seenGuards : Array Name := #[]
  for name in guarded do
    if seenGuards.contains name || !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate or unbound source guard: {name}"
    seenGuards := seenGuards.push name
  let mut seenOwners : Array Name := #[]
  let mut explicitEdgeCount := 0
  for (owner, expected) in recordedImports do
    if seenOwners.contains owner then
      throwError m!"Duplicate outgoing compact upper-provider implementation module: {owner}"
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
    logInfo m!"COMPACT_OUTGOING_UPPER_PROVIDERS_IMPORTS {row.compress}"
  unless explicitEdgeCount == 45 do
    throwError "Different outgoing compact upper-provider implementation import count"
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
    unless seenGuards.contains name do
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
      ("literal_guard", toJson (seenGuards.contains name)),
      ("kind", toJson expectedKind), ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)), ("type", toJson signature)]
    logInfo m!"COMPACT_OUTGOING_UPPER_PROVIDERS_PUBLIC {row.compress}"
  let mut authoredPrivate : Array Name := #[]
  for (userName, owner, expectedKind) in privateHeads do
    let name ← resolvePrivate owner userName
    unless owners.contains owner && !(authoredPrivate.contains name) &&
        kindOf (fullEnv.find? name).get! == expectedKind do
      throwError m!"Incorrect authored private head: {name}"
    authoredPrivate := authoredPrivate.push name
    let info := (fullEnv.find? name).get!
    let signature ← render info.type
    if signature.contains '⋯' then
      throwError m!"Incomplete private signature rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("source_name", toJson userName.toString), ("kind", toJson expectedKind),
      ("type_fingerprint", toJson ((hash info.type).toNat)), ("type", toJson signature)]
    logInfo m!"COMPACT_OUTGOING_UPPER_PROVIDERS_PRIVATE {row.compress}"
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
    let localGuards := guarded.filter (fun n ↦ actualOrigin n == some owner)
    let spectral := owner == `JainFirst.Validation.OriginalCompactOutgoingUpperSpectral
    let publicCount : Nat := if spectral then 1 else 2
    let privateCount : Nat := if spectral then 1 else 0
    unless localPublic.size == publicCount && localPrivate.size == privateCount &&
        localGuards.size == publicCount do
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
      -- The three roots introduce no kernel inductives or primitives.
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
        ("authored_private", toJson (authoredPrivate.contains name)),
        ("literal_guard", toJson (guarded.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson ((hash value).toNat)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"COMPACT_OUTGOING_UPPER_PROVIDERS_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson localPublic.size),
      ("required_theorems", toJson ((localPublic.filter (fun x ↦ x.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((localPublic.filter (fun x ↦ x.2.2 == "definition")).size)),
      ("authored_private", toJson localPrivate.size),
      ("literal_guard_heads", toJson localGuards.size),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_OUTGOING_UPPER_PROVIDERS_ORIGIN {summary.compress}"
  for name in seenPublic ++ authoredPrivate do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for the outgoing compact upper providers"
  let total := Json.mkObj [
    ("modules", toJson owners.size),
    ("implementation_edges", toJson explicitEdgeCount),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson seenPublic.size),
    ("required_theorems", toJson ((required.filter (fun r ↦ r.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun r ↦ r.2.2 == "definition")).size)),
    ("authored_private", toJson authoredPrivate.size),
    ("literal_guard_heads", toJson seenGuards.size),
    ("terminals", toJson (guarded.map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_OUTGOING_UPPER_PROVIDERS_TOTAL {total.compress}"
