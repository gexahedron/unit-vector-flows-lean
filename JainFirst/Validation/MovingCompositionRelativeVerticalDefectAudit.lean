module

public import JainFirst.Validation.MovingCompositionRelativeVerticalDefect
import all JainFirst.Validation.MovingCompositionRelativeVerticalDefect
import Lean

/-!
Same held moving frame: compare the relative Hamiltonian's vertical
zeroth coefficient to its zero-relative-channel baseline in the same
tube. Check the actual implementation origin, including all generated
and private names. This does not construct a frame, a finite carrier,
or either product of a glued inverse.
-/

open Lean Elab Command

set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.MovingCompositionRelativeVerticalDefect]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Validation.MovingCompositionExterior.heldClockLpFour, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.dropRelativeChannel, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "definition"),
    (`JainFirst.Validation.MovingCompositionExterior.heldFramedForce, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "definition"),
    (`JainFirst.Validation.MovingCompositionExterior.held_relative_vertical_identity, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.held_relative_vertical_eventually_small, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem")]
  let privateHeads : Array (Name × Name × String) := #[
    (`JainFirst.Validation.MovingCompositionExterior.uniform_clock_column, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.actualSphereCarrier, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "definition"),
    (`JainFirst.Validation.MovingCompositionExterior.isClosed_actualSphereCarrier, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.actualSphereCarrier_incl, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.actualSphereCarrier_open, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.responseDomain, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "definition"),
    (`JainFirst.Validation.MovingCompositionExterior.responseDomain_isOpen, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.heldFramedForce_smooth, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.clock_at_baseline, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.heldCentres, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "definition"),
    (`JainFirst.Validation.MovingCompositionExterior.heldCentres_compact, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.heldCentres_mem, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.heldCentres_of_realized, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.force_on_held_displacement, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem"),
    (`JainFirst.Validation.MovingCompositionExterior.baseline_at_displacement, `JainFirst.Validation.MovingCompositionRelativeVerticalDefect, "theorem")]
  let guarded : Array Name := #[
    `JainFirst.Validation.MovingCompositionExterior.held_relative_vertical_identity,
    `JainFirst.Validation.MovingCompositionExterior.held_relative_vertical_eventually_small]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.MovingCompositionRelativeVerticalDefect, true, false),
    (`JainFirst.Validation.MovingCompositionRelativeVerticalDefect, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.MovingCompositionRelativeVerticalDefect, #[
      (`JainFirst.Validation.CompositionBoundedHamiltonian, true, false),
      (`JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces, true, false),
      (`JainFirst.Floer.V4.PairExistence.CompactFiberDerivative, true, false),
      (`JainFirst.Floer.V4.PairExistence.CompactFiberDerivative, false, true),
      (`JainFirst.Unconditional.ContinuationPreglueResidual.Frame, false, false),
      (`JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients, true, false),
      (`JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure, true, false),
      (`JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain, false, true),
      (`JainFirst.Floer.V4.PairExistence.SpatialStripTube, false, true),
      (`JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm, false, true),
      (`JainFirst.Floer.StripDomain, false, true),
      (`Mathlib.Analysis.Calculus.ContDiff.Defs, false, false),
      (`Mathlib.Topology.UniformSpace.HeineCantor, false, false),
      (`Mathlib.Tactic, false, false)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.MovingCompositionRelativeVerticalDefectAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected moving relative vertical audit module or direct imports"
  unless owners.size == 1 && recordedImports.map Prod.fst == owners &&
      required.size == 5 && privateHeads.size == 15 && guarded.size == 2 &&
      (required.filter (fun r ↦ r.2.2 == "theorem")).size == 3 &&
      (required.filter (fun r ↦ r.2.2 == "definition")).size == 2 &&
      (privateHeads.filter (fun r ↦ r.2.2 == "theorem")).size == 12 &&
      (privateHeads.filter (fun r ↦ r.2.2 == "definition")).size == 3 do
    throwError "Wrong moving relative vertical audit manifest size, kind or origin order"
  let mut seenGuards : Array Name := #[]
  for name in guarded do
    if seenGuards.contains name || !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate or unbound source guard: {name}"
    seenGuards := seenGuards.push name
  let mut seenOwners : Array Name := #[]
  let mut explicitEdgeCount := 0
  for (owner, expected) in recordedImports do
    if seenOwners.contains owner then
      throwError m!"Duplicate moving relative vertical implementation module: {owner}"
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
    logInfo m!"MOVING_RELATIVE_VERTICAL_IMPORTS {row.compress}"
  unless explicitEdgeCount == 14 do
    throwError "Different moving relative vertical implementation import count"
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
    let signature ← render info.type
    if signature.contains '⋯' then
      throwError m!"Incomplete signature rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("kind", toJson expectedKind), ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)), ("type", toJson signature)]
    logInfo m!"MOVING_RELATIVE_VERTICAL_PUBLIC {row.compress}"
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
    logInfo m!"MOVING_RELATIVE_VERTICAL_PRIVATE {row.compress}"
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
    unless localPublic.size == 5 && localPrivate.size == 15 && localGuards.size == 2 do
      throwError m!"Wrong distribution of authored heads or literal guards for {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name || actualOrigin name != some owner then
        throwError m!"Duplicate or foreign declaration in {owner}: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name |
        throwError m!"Missing declaration from full environment: {name}"
      if kindOf info == "axiom" || !(closedExpr info.type) then
        throwError m!"New axiom or open declaration type: {name}"
      if let some value := info.value? (allowOpaque := true) then
        unless closedExpr value do
          throwError m!"Open declaration body: {name}"
      let axioms ← collectAxioms name
      -- Source #guard_msgs fixes printed order; the traversal independently
      -- checks the exact set, separately for both vertical theorems.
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
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"MOVING_RELATIVE_VERTICAL_AXIOMS {row.compress}"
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
    logInfo m!"MOVING_RELATIVE_VERTICAL_ORIGIN {summary.compress}"
  for name in seenPublic ++ authoredPrivate do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for moving relative vertical inputs"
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
  logInfo m!"MOVING_RELATIVE_VERTICAL_TOTAL {total.compress}"
