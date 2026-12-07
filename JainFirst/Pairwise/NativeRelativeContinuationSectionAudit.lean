module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionGerm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCore
public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails
public import JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionGerm
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCore
import all JainFirst.Pairwise.NativeRelativeContinuationSectionTails
import all JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm
import Lean

/-!
# Exhaustive origin and recursive axiom audit for relative continuation sections

Every declaration originating in the listed implementation modules is audited,
including private and generated declarations. Each required public head retains
its actual origin, exported visibility and declaration kind. Recursive axioms
are restricted to the three standard Lean axioms.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionGerm, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.spatialRelativeSection_parameter_at_center_uncut_of_eventuallyEq, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionCore, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_section_realizes, "theorem"),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_section_jointAtCenter, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationSectionTails, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.sourceTails, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.abs_neck_add_one_le, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.autonomous_exact, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.residual_eq_of_exact, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_identity_of_nonpos, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_exact_common_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_exact_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_residual_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_exact_common_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_exact_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_residual_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_clock_common_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_compactClock_local_tails, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_profile_local_tails, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_geometricDerivative_isFredholm, "theorem"),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_geometricDerivative_index, "theorem")])]
  unless owners.size == 4 do
    throwError "Unexpected relative-section origin count"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate implementation origin: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Origin is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Origin is not a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin inventory: {owner}"
    for (name, requiredKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported required public head: {name}"
      if isPrivateName name then
        throwError m!"Required public head is private: {name}"
      unless names.contains name do
        throwError m!"Required public head has the wrong actual origin: {name}"
      let actualKind ← match fullEnv.find? name with
        | some (.thmInfo _) => pure "theorem"
        | some (.defnInfo _) => pure "definition"
        | some (.inductInfo _) => pure "inductive"
        | _ => throwError m!"Unexpected declaration kind for required head: {name}"
      unless actualKind == requiredKind do
        throwError m!"Wrong declaration kind for {name}: {actualKind}, expected {requiredKind}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_RELATIVE_SECTION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_RELATIVE_SECTION_ORIGIN {summary.compress}"
  unless seenRequired.size == 19 do
    throwError "Unexpected required public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_RELATIVE_SECTION_SUMMARY {summary.compress}"
