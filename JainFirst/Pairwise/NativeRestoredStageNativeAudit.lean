module

public import JainFirst.Pairwise.NativeRestoredStageNative
import all JainFirst.Pairwise.NativeRestoredStageNative
public import JainFirst.Pairwise.NativeRestoredStageClassClocks
import all JainFirst.Pairwise.NativeRestoredStageClassClocks
public import JainFirst.Pairwise.NativeRestoredStageClass
import all JainFirst.Pairwise.NativeRestoredStageClass
public import JainFirst.Pairwise.NativeRestoredStageEnergyAdd
import all JainFirst.Pairwise.NativeRestoredStageEnergyAdd
import Lean

/-! Exhaustive actual-origin, exported-API and standard-three-axiom audit
for original restored-stage native recovery, class and energy addition.
Every private/generated declaration of every implementation origin is checked. -/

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
    (`JainFirst.Pairwise.NativeRestoredStageNative, #[
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_region_boundary, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_nativeStrip, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedFrames_nativeStrip, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedFrames_nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_region_relative_homotopy, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_region_class_eq, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.restoredPreglue_nativeStrip_class, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageClassClocks, #[
      (`JainFirst.Pairwise.NativeRestoredStage.exists_stageChordFlowChartTube_uniform_chord_displacement, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_stageChordFlowPreglue_neck_close, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.exists_stageGluing_compact_tail_cut, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_stagePreglue_close_concatenation, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageClass, #[
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_stagePreglue_relative_concatenation, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_stagePreglue_signedSquareClass_eq_add, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.originalConstruction_proper_literal, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_region_relative_concatenation, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_region_class_add, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_nativeStrip_class_add, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_class_add, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageEnergyAdd, #[
      (`JainFirst.Pairwise.NativeRestoredStage.finalFrame_class_add_of_reparam_homotopy, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.finalFrame_nativeClass_area, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.energy_add_of_finalFrame_class, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_nativeStrip_energy_add, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_energy_add, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_nativeStrip_nonstationary, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_nonstationary, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.tendsto_retainedFrames_nativeStrip_energy, "theorem")])]
  unless expected.size == 4 do
    throwError "Restored native audit must check four implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 27 do
    throwError "Restored native audit must check 27 public heads"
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
      logInfo m!"RESTORED_STAGE_NATIVE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RESTORED_STAGE_NATIVE_ORIGIN {summary.compress}"
