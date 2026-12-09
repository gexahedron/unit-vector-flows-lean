module

public import JainFirst.Pairwise.NativeRestoredStageGeometry
import all JainFirst.Pairwise.NativeRestoredStageGeometry
public import JainFirst.Pairwise.NativeRestoredStageRecovery
import all JainFirst.Pairwise.NativeRestoredStageRecovery
public import JainFirst.Pairwise.NativeRestoredStageEquation
import all JainFirst.Pairwise.NativeRestoredStageEquation
public import JainFirst.Pairwise.NativeRestoredStageEnergy
import all JainFirst.Pairwise.NativeRestoredStageEnergy
import Lean

/-! Exhaustive actual-origin and exported-API audit for smooth recovery of
literal restored-offset stage corrections. Private and generated declarations
are included. Required theorem heads are checked for
exact owner, visibility and kernel declaration kind. Recursive axioms are
restricted to the standard three. Source and artifact hashes are bound
externally. -/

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
    (`JainFirst.Pairwise.NativeRestoredStageGeometry, #[
      (`JainFirst.Pairwise.NativeRestoredStage.background_smooth, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.trace, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageRecovery, #[
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_zero_smooth, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedFrames_zero_smooth, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageEquation, #[
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_zero_physical_equation, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedFrames_zero_physical_equation, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageEnergy, #[
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_zero_finiteEnergy, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedFrames_zero_finiteEnergy, "theorem")])]
  unless expected.size == 4 do
    throwError "Restored stage audit must check exactly four implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 8 do
    throwError "Restored stage audit must check exactly eight required public API heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate restored stage implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Restored stage owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing restored stage implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Restored stage owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Restored stage owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Restored stage actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required restored stage declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate restored stage public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported restored stage public head: {name}"
      if isPrivateName name then
        throwError m!"Required restored stage head is private: {name}"
      unless names.contains name do
        throwError m!"Required restored stage head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required restored stage head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong restored stage declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive restored stage axiom in {name}: {axiomName}"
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
      logInfo m!"RESTORED_STAGE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RESTORED_STAGE_ORIGIN {summary.compress}"
