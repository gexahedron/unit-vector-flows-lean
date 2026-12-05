module

public import JainFirst.Pairwise.NativeBaseStagePreglueError
import all JainFirst.Pairwise.NativeBaseStagePreglueError
public import JainFirst.Pairwise.NativeBaseStagePreglueClocks
import all JainFirst.Pairwise.NativeBaseStagePreglueClocks
public import JainFirst.Pairwise.NativeBaseStagePreglueClass
import all JainFirst.Pairwise.NativeBaseStagePreglueClass
public import JainFirst.Pairwise.NativeBaseStagePreglueEnergy
import all JainFirst.Pairwise.NativeBaseStagePreglueEnergy
import Lean

/-! Exhaustive actual-origin, exported-theorem and recursive standard-three-axiom
audit of the original base and all-stage preglue error, class and energy package.
Every originating private and generated declaration is included. -/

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
    (`JainFirst.Pairwise.NativeBaseStagePreglueError, #[
      (`JainFirst.Pairwise.OrdinaryStagePreglue.BasePregluePacket.map_unique, "theorem"),
      (`JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.map_eq_allStage, "theorem"),
      (`JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.centre_norm_eq_allStage, "theorem"),
      (`JainFirst.Pairwise.OrdinaryStagePreglue.restoredErrorForEvery_allStage, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStagePreglueClocks, #[
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_basePreglue_neck_close, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_basePreglue_close_concatenation, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStagePreglueClass, #[
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_basePreglue_relative_concatenation, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_allStagePreglue_relative_concatenation, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_region_relative_concatenation_allStage, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_region_class_add_allStage, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_class_add_allStage, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStagePreglueEnergy, #[
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_restoredPreglue_nativeStrip_energy_add_allStage, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_energy_add_allStage, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_nonstationary_allStage, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_exponent_add_allStage, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedFrames_nativeStrip_monomial_mul_allStage, "theorem")])]
  unless expected.size == 4 do
    throwError "Base/all-stage preglue audit must check four implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 16 do
    throwError "Base/all-stage preglue audit must check 16 public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate base/all-stage preglue implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Base/all-stage preglue owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing base/all-stage preglue implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Base/all-stage preglue owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Base/all-stage preglue owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Base/all-stage preglue actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required base/all-stage preglue declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate base/all-stage preglue public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported base/all-stage preglue public head: {name}"
      if isPrivateName name then
        throwError m!"Required base/all-stage preglue head is private: {name}"
      unless names.contains name do
        throwError m!"Required base/all-stage preglue head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required base/all-stage preglue head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong base/all-stage preglue declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive base/all-stage preglue axiom in {name}: {axiomName}"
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
      logInfo m!"BASE_STAGE_PREGLUE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"BASE_STAGE_PREGLUE_ORIGIN {summary.compress}"
