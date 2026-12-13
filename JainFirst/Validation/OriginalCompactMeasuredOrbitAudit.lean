module

public import JainFirst.Validation.OriginalCompactMeasuredOneIsolation
public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
import all JainFirst.Validation.OriginalCompactMeasuredOneIsolation
import all JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
import Lean

/-!
Joint audit of the same native translation quotient and fixed-state
index-one equivalence at the original identity datum. The quotient
and both actual chords are retained; no count finiteness or global
cut conclusion is tested. The equivalence definition, as well as both
theorems, has its own literal axiom guard. All generated declarations
in the two implementation origins enter the census.
-/

open Lean Elab Command

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.OriginalCompactMeasuredOneIsolation,
    `JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactEndInverse.compact_measured_one_isolated, `JainFirst.Validation.OriginalCompactMeasuredOneIsolation, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.compact_measured_one_of_isolated, `JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.compact_isolated_equiv_measured_one, `JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, "definition")]
  let privateHeads : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactEndInverse.fixed_readout_full, `JainFirst.Validation.OriginalCompactMeasuredOneIsolation, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.fixed_readout_dimension_le_one, `JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.shift_embedding, `JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.nearby_identity_translates, `JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, "theorem")]
  let sourceInstances : Array Name := #[]
  let guarded : Array Name := #[
    `JainFirst.Unconditional.CompactEndInverse.compact_measured_one_isolated,
    `JainFirst.Unconditional.CompactEndInverse.compact_measured_one_of_isolated,
    `JainFirst.Unconditional.CompactEndInverse.compact_isolated_equiv_measured_one]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactMeasuredOneIsolation, true, false),
    (`JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, true, false),
    (`JainFirst.Validation.OriginalCompactMeasuredOneIsolation, false, true),
    (`JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.OriginalCompactMeasuredOneIsolation, #[
      (`JainFirst.Unconditional.CompactEndInverse.Measured, true, false),
      (`JainFirst.Unconditional.CompactCompositionInverse.Packet, true, false),
      (`JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph, true, false),
      (`JainFirst.Native.StripShiftQuotientTopology, true, false),
      (`JainFirst.Analysis.NativeCurveLocalFullness, false, false),
      (`JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit, false, false),
      (`JainFirst.Floer.StripShiftSeparation, false, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, false, true),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout, false, true),
      (`JainFirst.Pairwise.NativeRelativeContinuationCompactRelative, false, true),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.Floer.StripCore, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.V4.PairExistence.SpatialStripTube, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index, false, true),
      (`Mathlib.MeasureTheory.Function.LpSpace.Complete, false, false)]),
    (`JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv, #[
      (`JainFirst.Validation.OriginalCompactMeasuredOneIsolation, true, false),
      (`JainFirst.Floer.IsolatedStripCore, true, false),
      (`JainFirst.Validation.OriginalCompactIdentityFaceConverse, false, false),
      (`JainFirst.Unconditional.CompactRelativeEnergy.Energy, false, false),
      (`JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative, false, false),
      (`JainFirst.Floer.StripShiftSeparation, false, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, false, true),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout, false, true),
      (`JainFirst.Pairwise.NativeRelativeContinuationCompactRelative, false, true),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.Floer.StripCore, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.V4.PairExistence.SpatialStripTube, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`TauCeti.Analysis.Fredholm.LevelSet.Basic, false, true),
      (`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index, false, true),
      (`TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain, false, false),
      (`Mathlib.MeasureTheory.Function.LpSpace.Complete, false, false),
      (`Mathlib.Topology.Homeomorph.Lemmas, false, false),
      (`Mathlib.Topology.OpenPartialHomeomorph.Basic, false, false),
      (`Mathlib.Logic.Equiv.Basic, false, false)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalCompactMeasuredOrbitAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected compact measured orbit audit module or direct imports"
  unless owners.size == 2 && recordedImports.map Prod.fst == owners &&
      required.size == 3 && privateHeads.size == 4 && sourceInstances.isEmpty &&
      guarded.size == 3 && expectedAudit.size == 5 &&
      required.map Prod.fst == guarded &&
      (required.filter (fun r ↦ r.2.2 == "theorem")).size == 2 &&
      (required.filter (fun r ↦ r.2.2 == "definition")).map Prod.fst ==
        #[`JainFirst.Unconditional.CompactEndInverse.compact_isolated_equiv_measured_one] &&
      privateHeads.all (fun r ↦ r.2.2 == "theorem") do
    throwError "Wrong compact measured orbit audit manifest size, kind or origin order"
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
      throwError m!"Duplicate compact measured orbit implementation module: {owner}"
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
    logInfo m!"COMPACT_MEASURED_ORBIT_IMPORTS {row.compress}"
  unless explicitEdgeCount == 40 do
    throwError "Different compact measured orbit implementation import count"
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
    unless (expectedKind == "theorem" || expectedKind == "definition") &&
        seenGuards.contains name do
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
    logInfo m!"COMPACT_MEASURED_ORBIT_PUBLIC {row.compress}"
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
    logInfo m!"COMPACT_MEASURED_ORBIT_PRIVATE {row.compress}"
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
    unless localInstances.isEmpty && (
      (owner == `JainFirst.Validation.OriginalCompactMeasuredOneIsolation && localPublic.size == 1 && localPrivate.size == 1 && localGuards.size == 1) ||
      (owner == `JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv && localPublic.size == 2 && localPrivate.size == 3 && localGuards.size == 2)) do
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
      -- These roots introduce no kernel inductives or primitives.
      -- Fail closed instead of silently bypassing any reduction rules.
      unless kindOf info == "theorem" || kindOf info == "definition" || kindOf info == "opaque" do
        throwError m!"Unexpected primitive or inductive declaration: {name}"
      let some value := info.value? (allowOpaque := true) |
        throwError m!"Missing body in full inspection of proof, definition or opaque: {name}"
      unless closedExpr value do
        throwError m!"Open declaration body: {name}"
      let axioms ← collectAxioms name
      -- Source #guard_msgs fixes printed order; the traversal independently
      -- checks the exact set, including the guarded equivalence definition.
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
      logInfo m!"COMPACT_MEASURED_ORBIT_AXIOMS {row.compress}"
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
    logInfo m!"COMPACT_MEASURED_ORBIT_ORIGIN {summary.compress}"
  for name in seenPublic ++ authoredPrivate do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for compact measured orbit inputs"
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
    ("same_fixed_identity_state", toJson true),
    ("guarded_quotient_equivalence", toJson true),
    ("finiteness_and_cut_not_tested", toJson true),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_MEASURED_ORBIT_TOTAL {total.compress}"
