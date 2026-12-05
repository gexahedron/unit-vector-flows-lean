module

public import JainFirst.Pairwise.NativeRestoredStageCorrection
import all JainFirst.Pairwise.NativeRestoredStageCorrection
public import JainFirst.Pairwise.NativeRestoredStageCorrectionFinite
import all JainFirst.Pairwise.NativeRestoredStageCorrectionFinite
import Lean

/-! Exhaustive actual-origin/private/generated/public-API and recursive Std3 audit
for actual Newton zeros and native recovery on the original retained proper-stage family,
including the complete finite original broken-pair carrier.
Strict source and artifact hashes are bound by the external build receipts. -/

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
    (`JainFirst.Pairwise.NativeRestoredStageCorrection, #[
      (`JainFirst.Pairwise.NativeRestoredStage.RestoredStageCorrectionData, "inductive"),
      (`JainFirst.Pairwise.NativeRestoredStage.exists_retainedStage_corrections, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedStageCorrection_nativeStrip, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedStageCorrection_nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.tendsto_retainedStageCorrection_norm, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedStageCorrection_nativeStrip_invariants, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedStageCorrection_nativeStrip_nonstationary, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.exists_retainedStage_native_corrections, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageCorrectionFinite, #[
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.leftRepresentative, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.rightRepresentative, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.leftRepresentative_point, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.rightRepresentative_point, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.leftRepresentative_energy, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.rightRepresentative_energy, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.frames, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.properStageBrokenConfigurations_finite, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RestoredStageCorrectionData.withBounds, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData, "inductive"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.nativeStrip, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.tendsto_energy, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.exists_retainedStageCorrectionFiniteData, "theorem")])]
  unless expected.size == 2 do
    throwError "Retained stage correction audit must check exactly two implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 24 do
    throwError "Retained stage correction audit must check exactly 24 public declaration heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate retained stage correction implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Retained stage correction owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained stage correction implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained stage correction owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained stage correction owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Retained stage correction actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless expectedKind == "theorem" || expectedKind == "definition" || expectedKind == "inductive" do
        throwError m!"Unsupported required retained stage correction declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate retained stage correction public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported retained stage correction public head: {name}"
      if isPrivateName name then
        throwError m!"Required retained stage correction head is private: {name}"
      unless names.contains name do
        throwError m!"Required retained stage correction head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required retained stage correction head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong retained stage correction declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained stage correction axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_STAGE_CORRECTION_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_STAGE_CORRECTION_ORIGIN {summary.compress}"
