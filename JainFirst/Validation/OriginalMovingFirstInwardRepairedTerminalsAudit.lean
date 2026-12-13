module

public import JainFirst.Validation.OriginalMovingQuarterBallMass
import all JainFirst.Validation.OriginalMovingQuarterBallMass
public import JainFirst.Validation.OriginalMovingUnpuncturedZeroChord
import all JainFirst.Validation.OriginalMovingUnpuncturedZeroChord
public import JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor
import all JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor
import Lean

/-! Independent all-origin audit of the three exact repaired first-inward support terminals.
The stock four prerequisite modules are not edited or included among fresh roots. This gate
neither constructs an outward full path nor matches an adjacent level. -/

open Lean Elab Command

set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.OriginalMovingQuarterBallMass,
     `JainFirst.Validation.OriginalMovingUnpuncturedZeroChord,
     `JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor]
  let required : Array (Name × Name × String) := #[
     (`JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_subset_shifted_disc, `JainFirst.Validation.OriginalMovingQuarterBallMass, "theorem"),
     (`JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_mass_le_shifted_native_footprint, `JainFirst.Validation.OriginalMovingQuarterBallMass, "theorem"),
     (`JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_integer_footprints_cover, `JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, "theorem"),
     (`JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_shifted_footprint_integral_eq_mass, `JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, "theorem"),
     (`JainFirst.Private.OriginalMovingUnpuncturedZeroChord.same_unpunctured_original_band_is_complete_zero_energy_chord, `JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, "theorem"),
     (`JainFirst.Private.OriginalMovingUnpuncturedZeroChord.not_bad_slices_of_same_unpunctured_original_band, `JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, "theorem"),
     (`JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.left_exterior_escape_of_all_retained_centres, `JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor, "theorem"),
     (`JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_fulltime_exact_endpoint_windows, `JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor, "theorem"),
     (`JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_heterogeneous_endpoint_passage, `JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor, "theorem")]
  let privateHeads : Array (Name × Name × String) := #[]
  let guarded : Array Name := #[`JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_subset_shifted_disc,
     `JainFirst.Private.OriginalMovingQuarterBallMass.original_quarterBall_mass_le_shifted_native_footprint,
     `JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_integer_footprints_cover,
     `JainFirst.Private.OriginalMovingUnpuncturedZeroChord.original_shifted_footprint_integral_eq_mass,
     `JainFirst.Private.OriginalMovingUnpuncturedZeroChord.same_unpunctured_original_band_is_complete_zero_energy_chord,
     `JainFirst.Private.OriginalMovingUnpuncturedZeroChord.not_bad_slices_of_same_unpunctured_original_band,
     `JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.left_exterior_escape_of_all_retained_centres,
     `JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_fulltime_exact_endpoint_windows,
     `JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_heterogeneous_endpoint_passage]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
     (`JainFirst.Validation.OriginalMovingQuarterBallMass, true, false),
     (`JainFirst.Validation.OriginalMovingQuarterBallMass, false, true),
     (`JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, true, false),
     (`JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, false, true),
     (`JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor, true, false),
     (`JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor, false, true),
     (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
     (`JainFirst.Validation.OriginalMovingQuarterBallMass, #[
       (`JainFirst.Unconditional.MovingHomotopyLevels.Footprint, true, false),
       (`JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing, true, false),
       (`Mathlib.Analysis.Complex.Norm, true, false),
       (`Mathlib.MeasureTheory.Integral.Bochner.Set, true, false),
       (`JainFirst.StripCompactnessRescaling, false, true)]),
     (`JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, #[
       (`JainFirst.Validation.OriginalMovingDependentWindowDensity, true, false),
       (`JainFirst.Unconditional.MovingHomotopyLevels.Footprint, true, false),
       (`JainFirst.Unconditional.ContinuationChordMatching.Complete, true, false),
       (`Mathlib.Analysis.Complex.Norm, true, false),
       (`Mathlib.Algebra.Order.Floor.Defs, true, false),
       (`JainFirst.StripCompactnessRescaling, false, true)]),
     (`JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor, #[
       (`JainFirst.Unconditional.MovingHomotopyLevels.Escape, true, false),
       (`JainFirst.Unconditional.ContinuationEndWindowPassage.SelectedTargets, true, false),
       (`JainFirst.Unconditional.CylindricalAlignedMembers.Readback, true, false),
       (`Mathlib.Tactic.Linarith, false, false)])]
  let expectedAuthored : Array (Name × Nat) := #[
     (`JainFirst.Validation.OriginalMovingQuarterBallMass, 2),
     (`JainFirst.Validation.OriginalMovingUnpuncturedZeroChord, 4),
     (`JainFirst.Validation.OriginalMovingLeftExteriorEndpointDonor, 3)]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalMovingFirstInwardRepairedTerminalsAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected negative first-inward repaired terminals audit module or direct imports"
  unless owners.size == 3 && recordedImports.map Prod.fst == owners &&
      expectedAuthored.map Prod.fst == owners &&
      required.size == 9 && privateHeads.size == 0 && guarded.size == 9 &&
      required.all (fun r ↦ r.2.2 == "theorem") do
    throwError "Wrong negative first-inward repaired terminals audit manifest size, kind or origin order"
  let mut seenGuards : Array Name := #[]
  for name in guarded do
    if seenGuards.contains name || !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate or unbound source guard: {name}"
    seenGuards := seenGuards.push name
  let mut seenOwners : Array Name := #[]
  let mut explicitEdgeCount := 0
  for (owner, expected) in recordedImports do
    if seenOwners.contains owner then
      throwError m!"Duplicate negative first-inward repaired terminals implementation module: {owner}"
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
    logInfo m!"ORIGINAL_MOVING_FIRST_INWARD_REPAIRED_TERMINALS_IMPORTS {row.compress}"
  unless explicitEdgeCount == 15 do
    throwError "Different negative first-inward repaired terminals implementation import count"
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
    logInfo m!"ORIGINAL_MOVING_FIRST_INWARD_REPAIRED_TERMINALS_PUBLIC {row.compress}"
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
    logInfo m!"ORIGINAL_MOVING_FIRST_INWARD_REPAIRED_TERMINALS_PRIVATE {row.compress}"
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
    let expectedRows := expectedAuthored.filter (fun r ↦ r.1 == owner)
    unless expectedRows.size == 1 do
      throwError m!"Missing or duplicate authored-head count for {owner}"
    let expectedCount := expectedRows[0]!.2
    unless localPublic.size == expectedCount && localPrivate.isEmpty &&
        localGuards.size == expectedCount do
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
      else if kindOf info == "theorem" || kindOf info == "definition" || kindOf info == "opaque" then
        throwError m!"Missing body in full inspection of proof, definition or opaque: {name}"
      let axioms ← collectAxioms name
      -- Source #guard_msgs fixes printed order; the traversal independently
      -- checks the exact set, for the nine required original supplied-row theorem heads.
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
      logInfo m!"ORIGINAL_MOVING_FIRST_INWARD_REPAIRED_TERMINALS_AXIOMS {row.compress}"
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
    logInfo m!"ORIGINAL_MOVING_FIRST_INWARD_REPAIRED_TERMINALS_ORIGIN {summary.compress}"
  for name in seenPublic ++ authoredPrivate do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for negative first-inward repaired terminals inputs"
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
  logInfo m!"ORIGINAL_MOVING_FIRST_INWARD_REPAIRED_TERMINALS_TOTAL {total.compress}"
