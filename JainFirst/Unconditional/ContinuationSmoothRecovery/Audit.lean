module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Weak
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interior
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Boundary
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Ends
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Weak
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Interior
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Boundary
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Ends
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Moving
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Moving
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Paper
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Paper
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Consumer
import all JainFirst.Unconditional.ContinuationSmoothRecovery.Consumer
import Lean

/-! Exhaustive actual-origin, public-type, kind and recursive-axiom audit of every owned implementation module in the designated continuation smooth recovery contribution. All private and generated declarations are included by module ownership. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def continuationSmoothRecoveryAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => continuationSmoothRecoveryAuditEraseIndent f
  | .append f g =>
      .append (continuationSmoothRecoveryAuditEraseIndent f) (continuationSmoothRecoveryAuditEraseIndent g)
  | .group f behavior => .group (continuationSmoothRecoveryAuditEraseIndent f) behavior
  | .tag n f => .tag n (continuationSmoothRecoveryAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Weak, #[
      (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.zero_isWeakCauchyRiemannOn, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Interior, #[
      (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.zero_smooth_interior, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Boundary, #[
      (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.zero_smooth_closedStrip_fixed, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.zero_smooth_closedStrip_moving, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Ends, #[
      (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.full_chord_limits, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.full_boundary_of_centre, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingFrames.NegativeBreakingFrames.full_boundary, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingFrames.PositiveBreakingFrames.full_boundary, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Compact, #[
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.CompactSmoothRecovery, "definition"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.compactSmoothRecovery, "theorem"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.compactSmoothRecovery_of_nondegenerateEnd, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Moving, #[
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.MovingSmoothRecovery, "definition"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.movingSmoothRecovery_of_geometry, "theorem"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.selectedMovingSmoothRecovery, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Paper, #[
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.PaperSmoothRecovery, "definition"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.paperSmoothRecovery_of_nonnegative, "theorem"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.paperSmoothRecovery, "theorem"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.retainedPaperSmoothRecovery, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Consumer, #[
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.FamilySmoothRecovery.recover_coherent_states, "theorem"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.FamilySmoothRecovery.recover_coherent_states_of_ball, "theorem")]),
    (`JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces, #[
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap, "inductive"),
      (`JainFirst.Unconditional.ContinuationSmoothRecovery.FamilySmoothRecovery, "definition")])]
  unless scopes.size == 9 do
    throwError "Continuation smooth recovery must audit exactly 9 implementation origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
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
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationSmoothRecovery." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation smooth recovery source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Incomplete continuation smooth recovery public-head audit inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated continuation smooth recovery origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation smooth recovery implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation smooth recovery origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation smooth recovery origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty continuation smooth recovery actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated continuation smooth recovery required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported continuation smooth recovery public head: {name}"
      if isPrivateName name then
        throwError m!"Required continuation smooth recovery head is private: {name}"
      unless names.contains name do
        throwError m!"Required continuation smooth recovery head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing continuation smooth recovery declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating continuation smooth recovery declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation smooth recovery axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((continuationSmoothRecoveryAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_SMOOTH_RECOVERY_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_SMOOTH_RECOVERY_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 22 do
    throwError "Continuation smooth recovery must audit exactly 22 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_SMOOTH_RECOVERY_SUMMARY {summary.compress}"

