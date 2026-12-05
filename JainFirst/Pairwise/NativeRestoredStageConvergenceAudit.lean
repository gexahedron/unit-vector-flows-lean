module

public import JainFirst.Pairwise.NativeRestoredStageDisplacement
import all JainFirst.Pairwise.NativeRestoredStageDisplacement
public import JainFirst.Pairwise.NativeRestoredStageConvergence
import all JainFirst.Pairwise.NativeRestoredStageConvergence
import Lean

/-! Exhaustive actual-origin, exported-theorem and recursive standard-three-axiom
audit of the original retained correction displacement and physical convergence.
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
    (`JainFirst.Pairwise.NativeRestoredStageDisplacement, #[
      (`JainFirst.Pairwise.NativeRestoredStage.coreSpatialDirection_norm_le, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.exists_rawTube_uniform_displacement, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.exists_coreTube_uniform_displacement, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedFrames_uniform_physical_displacement, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedStageCorrection_physical_displacement, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredStageConvergence, #[
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedStageCorrection_outer_displacement, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.eventually_retainedStageCorrection_shifted_displacement, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.tendstoUniformlyOn_retainedStageCorrection_shifted, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.tendstoLocallyUniformlyOn_retainedStageCorrection_shifts, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedStageCorrection_smooth_shifted_convergence, "theorem")])]
  unless expected.size == 2 do
    throwError "Restored convergence audit must check two implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 10 do
    throwError "Restored convergence audit must check 10 public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate restored convergence implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Restored convergence owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing restored convergence implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Restored convergence owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Restored convergence owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Restored convergence actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required restored convergence declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate restored convergence public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported restored convergence public head: {name}"
      if isPrivateName name then
        throwError m!"Required restored convergence head is private: {name}"
      unless names.contains name do
        throwError m!"Required restored convergence head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required restored convergence head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong restored convergence declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive restored convergence axiom in {name}: {axiomName}"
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
      logInfo m!"RESTORED_CONVERGENCE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RESTORED_CONVERGENCE_ORIGIN {summary.compress}"
