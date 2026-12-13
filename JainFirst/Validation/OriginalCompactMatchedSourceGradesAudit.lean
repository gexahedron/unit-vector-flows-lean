module

public import JainFirst.Validation.OriginalCompactTwoClockZeroDebit
public import JainFirst.Validation.OriginalCompactMatchedSourceGrades
import all JainFirst.Validation.OriginalCompactTwoClockZeroDebit
import all JainFirst.Validation.OriginalCompactMatchedSourceGrades
import Lean

/-!
Audit the scalar two-clock debit and the shared geometric comparison
for source index minus one or zero on an already completed, observed
and matched list. No extraction, graph caller or count identity is asserted.
Inspect every declaration of both origins, including generated ones.
-/

open Lean Elab Command

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.OriginalCompactTwoClockZeroDebit,
    `JainFirst.Validation.OriginalCompactMatchedSourceGrades]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactRelativeEnergy.two_clock_zero_debit, `JainFirst.Validation.OriginalCompactTwoClockZeroDebit, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.infinite_measured_source_grades, `JainFirst.Validation.OriginalCompactMatchedSourceGrades, "theorem")]
  let guarded : Array Name := #[
    `JainFirst.Unconditional.CompactRelativeEnergy.two_clock_zero_debit,
    `JainFirst.Unconditional.CompactRelativeEnergy.infinite_measured_source_grades]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactTwoClockZeroDebit, true, false),
    (`JainFirst.Validation.OriginalCompactMatchedSourceGrades, true, false),
    (`JainFirst.Validation.OriginalCompactTwoClockZeroDebit, false, true),
    (`JainFirst.Validation.OriginalCompactMatchedSourceGrades, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.OriginalCompactTwoClockZeroDebit, #[
      (`JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, true, false)]),
    (`JainFirst.Validation.OriginalCompactMatchedSourceGrades, #[
      (`JainFirst.Unconditional.FixedContinuationChain.CompactSummation, true, false),
      (`JainFirst.Validation.OriginalCompactMatchedCorrectionLimits, true, false),
      (`JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph, true, false),
      (`JainFirst.Unconditional.CompactRelativeEnergy.Energy, true, false),
      (`JainFirst.Unconditional.MovingEndInverse.Numeric, true, false),
      (`JainFirst.Validation.OriginalCompactTwoClockZeroDebit, true, false),
      (`JainFirst.Unconditional.MovingHomotopyLevels.Region, false, true),
      (`JainFirst.Unconditional.FixedContinuationChain.CompactOrdinary, false, true),
      (`JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates, false, true),
      (`JainFirst.Floer.V4.PairExistence.GraphLagrangians, false, true),
      (`JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData, false, true),
      (`JainFirst.Unconditional.MovingHomotopyLevels.Centres, false, true),
      (`JainFirst.Unconditional.MovingHomotopyLevels.Profile, false, true),
      (`JainFirst.Unconditional.FixedContinuationEnergy.SignedClass, false, true),
      (`JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection, false, true),
      (`JainFirst.Pairwise.NativeRelativeContinuationCompactRelative, false, true),
      (`JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, false, true),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.Floer.ContinuationEnergy, false, true),
      (`JainFirst.Floer.ContinuationEnds, false, true),
      (`JainFirst.Floer.SignedSquareClassCore, false, true),
      (`JainFirst.Floer.StripClassCore, false, true),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, false, true),
      (`JainFirst.Floer.StripCore, false, true),
      (`JainFirst.Floer.StripDomain, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index, false, false),
      (`Mathlib.Tactic.Ring, false, false)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalCompactMatchedSourceGradesAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected compact matched source grades audit module or direct imports"
  unless owners.size == 2 && recordedImports.map Prod.fst == owners &&
      required.size == 2 && guarded.size == 2 && required.map Prod.fst == guarded &&
      required.all (fun r ↦ r.2.2 == "theorem") do
    throwError "Wrong compact matched source grades audit manifest size, kind or origin order"
  let mut seenGuards : Array Name := #[]
  for name in guarded do
    if seenGuards.contains name || !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate or unbound source guard: {name}"
    seenGuards := seenGuards.push name
  let mut seenOwners : Array Name := #[]
  let mut explicitEdgeCount := 0
  for (owner, expected) in recordedImports do
    if seenOwners.contains owner then
      throwError m!"Duplicate compact matched source grades implementation module: {owner}"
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
    logInfo m!"COMPACT_MATCHED_SOURCE_GRADES_IMPORTS {row.compress}"
  unless explicitEdgeCount == 30 do
    throwError "Different compact matched source grades implementation import count"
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
    logInfo m!"COMPACT_MATCHED_SOURCE_GRADES_PUBLIC {row.compress}"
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
    unless localPublic.size == 1 && localGuards.size == 1 do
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
      -- The theorem-only roots introduce no kernel inductives or primitives.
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
        ("generated_or_auxiliary", toJson (!(seenPublic.contains name))),
        ("literal_guard", toJson (guarded.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson ((hash value).toNat)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"COMPACT_MATCHED_SOURCE_GRADES_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson localPublic.size),
      ("required_theorems", toJson ((localPublic.filter (fun x ↦ x.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((localPublic.filter (fun x ↦ x.2.2 == "definition")).size)),
      ("authored_private", toJson (0 : Nat)),
      ("generated_or_auxiliary", toJson (names.size - localPublic.size)),
      ("literal_guard_heads", toJson localGuards.size),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_MATCHED_SOURCE_GRADES_ORIGIN {summary.compress}"
  for name in seenPublic do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for the compact matched source grades application"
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
    ("generated_or_auxiliary", toJson (allNames.size - seenPublic.size)),
    ("literal_guard_heads", toJson seenGuards.size),
    ("terminals", toJson (guarded.map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_MATCHED_SOURCE_GRADES_TOTAL {total.compress}"
