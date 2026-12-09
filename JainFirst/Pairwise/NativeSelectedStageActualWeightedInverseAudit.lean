module

public import JainFirst.Pairwise.NativeSelectedStageInverseCoverage
import all JainFirst.Pairwise.NativeSelectedStageInverseCoverage
public import JainFirst.Pairwise.NativeSelectedStageInverseReadback
import all JainFirst.Pairwise.NativeSelectedStageInverseReadback
public import JainFirst.Pairwise.NativeSelectedStageInverseTopology
import all JainFirst.Pairwise.NativeSelectedStageInverseTopology
public import JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
import all JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
import Lean

/-! Exhaustive actual-origin and exported-API audit for the continuous
inverse of the original retained selected-stage weighted section. All
private and generated implementation declarations are included. Required
heads are checked for exact owner, public visibility and theorem kind.
Recursive axioms are restricted to the standard three. Exact source and
artifact provenance is recorded in the accompanying evidence packet. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let expected : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeSelectedStageInverseCoverage, #[
      (`JainFirst.Pairwise.NativeSelectedStageInverse.ambientDifference_memLp, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageInverse.exists_nativeNear_state, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageInverse.section_zero_of_actual_map, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageInverse.exists_nativeNear_actual_zero, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageInverseReadback, #[
      (`JainFirst.Pairwise.NativeSelectedStageInverse.exists_continuousBoundedReadback, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageInverseTopology, #[
      (`JainFirst.Pairwise.NativeSelectedStageInverse.exists_nativeZeroTopology, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse, #[
      (`JainFirst.Pairwise.NativeSelectedStageInverse.exists_completedPhysicalSection_actualWeightedInverse, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageInverse.exists_nativeSelectedStage_actualWeightedInverse, "theorem")])]
  unless expected.size == 4 do
    throwError "Actual weighted inverse audit must check exactly four implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 8 do
    throwError "Actual weighted inverse audit must check exactly eight required public theorem heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate actual weighted inverse implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Actual weighted inverse owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing actual weighted inverse implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Actual weighted inverse owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Actual weighted inverse owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Actual weighted inverse actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless expectedKind == "theorem" do
        throwError m!"Unsupported required actual weighted inverse declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate actual weighted inverse public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported actual weighted inverse public head: {name}"
      if isPrivateName name then
        throwError m!"Required actual weighted inverse head is private: {name}"
      unless names.contains name do
        throwError m!"Required actual weighted inverse head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required actual weighted inverse head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong actual weighted inverse declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive actual weighted inverse axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let requiredKind := (required.find? (fun requirement ↦ requirement.1 == name)).map Prod.snd
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf (fullEnv.find? name).get!)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson requiredKind.isSome),
        ("required_kind", toJson requiredKind),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ACTUAL_WEIGHTED_INVERSE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ACTUAL_WEIGHTED_INVERSE_ORIGIN {summary.compress}"
