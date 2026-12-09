module

public import JainFirst.Pairwise.NativeSelectedStageActualShiftLift
import all JainFirst.Pairwise.NativeSelectedStageActualShiftLift
import Lean

/-! Exhaustive actual-origin and exported-API audit of the SAME retained
original physical shift lift, including its two retained definitions and
all private/generated declarations. Recursive axioms are restricted to the
standard three. Exact source, current inputs and ancestor-boundary limits
are recorded separately. -/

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
    (`JainFirst.Pairwise.NativeSelectedStageActualShiftLift, #[
      (`JainFirst.Pairwise.NativeSelectedStageShift.continuous_nativeShiftMaps, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.exists_nativeSelectedStage_actualShiftLift, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftLift, "definition"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftLift_spec, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftRadius, "definition"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftRadius_spec, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftLift_eventually, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftLift_endpoints, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftLift_proof_irrel, "theorem")])]
  unless expected.size == 1 do
    throwError "Actual selected shift lift audit must check exactly one implementation owner"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 9 do
    throwError "Actual selected shift lift audit must check exactly nine required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 7 do
    throwError "Actual selected shift lift audit must require exactly seven theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 2 do
    throwError "Actual selected shift lift audit must require exactly two retained definitions"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate actual selected shift lift implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Actual selected shift lift owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing actual selected shift lift implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Actual selected shift lift owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Actual selected shift lift owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Actual selected shift lift actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required actual selected shift lift declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate actual selected shift lift public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported actual selected shift lift public head: {name}"
      if isPrivateName name then
        throwError m!"Required actual selected shift lift head is private: {name}"
      unless names.contains name do
        throwError m!"Required actual selected shift lift head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required actual selected shift lift head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong actual selected shift lift declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive actual selected shift lift axiom in {name}: {axiomName}"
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
      logInfo m!"ACTUAL_SHIFT_LIFT_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ACTUAL_SHIFT_LIFT_ORIGIN {summary.compress}"
