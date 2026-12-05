module

public import JainFirst.Pairwise.NativeBaseStageRetainedExterior
import all JainFirst.Pairwise.NativeBaseStageRetainedExterior
public import JainFirst.Pairwise.NativeBaseStageRetainedWindow
import all JainFirst.Pairwise.NativeBaseStageRetainedWindow
public import JainFirst.Pairwise.NativeBaseStageRetainedNeck
import all JainFirst.Pairwise.NativeBaseStageRetainedNeck
public import JainFirst.Pairwise.NativeBaseStageRetainedRound
import all JainFirst.Pairwise.NativeBaseStageRetainedRound
public import JainFirst.Pairwise.NativeBaseStageRetainedComparison
import all JainFirst.Pairwise.NativeBaseStageRetainedComparison
public import JainFirst.Pairwise.NativeBaseStageRetainedFiniteness
import all JainFirst.Pairwise.NativeBaseStageRetainedFiniteness
import Lean

/-! Exhaustive actual-origin/exported-kind/recursive-standard-three-axiom audit
of the actual retained empty-stage exterior and middle-patch geometry,
and the complete original isolated-fibre finiteness attachment.
Every originating private or generated declaration is included. This audit
does not credit these geometric inputs as a uniform inverse or correction. -/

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
    (`JainFirst.Pairwise.NativeBaseStageRetainedExterior, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_base_compactJetBackground, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_base_completedPhysicalSection_with_frame, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.nonempty_baseExteriorModels, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedWindow, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.eventually_baseLocal_neck_C1_small, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.eventually_baseNeck_fderivWithin_small, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.eventually_baseNeck_C1_small, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedNeck, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.eventually_baseStrip_raw_C1_small, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.eventually_base_rawCore_small, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.eventually_retained_rawCore_small_allStage, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedRound, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.piData_structure_eq_potentialProduct_at, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.base_roundEnds, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_base_roundSet_chartBall, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedComparison, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.nonempty_baseNeckChart, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.nonempty_baseMiddlePatchComparison, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_baseMiddlePatchComparison, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedFiniteness, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.originalPacket_nativeBase_isolated_finite, "theorem")])]
  unless expected.size == 6 do
    throwError "Base retained geometry audit must check six implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 16 do
    throwError "Base retained geometry audit must check 16 public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate base retained geometry implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Base retained geometry owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing base retained geometry implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Base retained geometry owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Base retained geometry owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Base retained geometry actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required base retained geometry declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate base retained geometry public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported base retained geometry public head: {name}"
      if isPrivateName name then
        throwError m!"Required base retained geometry head is private: {name}"
      unless names.contains name do
        throwError m!"Required base retained geometry head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required base retained geometry head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong base retained geometry declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive base retained geometry axiom in {name}: {axiomName}"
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
      logInfo m!"BASE_STAGE_RETAINED_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"BASE_STAGE_RETAINED_ORIGIN {summary.compress}"
