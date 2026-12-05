module

public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight
import all JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight
public import JainFirst.Pairwise.NativeBaseStageRetainedInverseSelection
import all JainFirst.Pairwise.NativeBaseStageRetainedInverseSelection
public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseGeometry
import all JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseGeometry
public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverse
import all JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverse
public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseFredholm
import all JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseFredholm
public import JainFirst.Pairwise.NativeBaseStageRetainedInverse
import all JainFirst.Pairwise.NativeBaseStageRetainedInverse
import Lean

/-! Exhaustive actual-origin, public export/kind and recursive standard-three
axiom audit of the base normalized-model selection, original chart tail
geometry, actual directional operators and retained splice inverse. The
exterior onto hypotheses of the final result remain explicit. -/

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
    (`JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.BaseModelWeightCap, "definition"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_baseModelWeightCap, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_baseNeck_rightInverse, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedInverseSelection, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.selectedWeightOrder_with_originalPacket_baseModels, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseGeometry, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_baseStrip_normalizedEnd_tails, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverse, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.isFredholm_baseSectionDirectional, "theorem"),
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_baseSectionDirectional_rightInverse, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseFredholm, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.isFredholm_baseSection, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageRetainedInverse, #[
      (`JainFirst.Pairwise.NativeBaseStageRetained.exists_baseRetainedRightInverse_of_exteriorOnto, "theorem")])]
  unless expected.size == 6 do
    throwError "Base retained inverse audit must check six implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 9 do
    throwError "Base retained inverse audit must check nine public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate base retained inverse implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Base retained inverse owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing base retained inverse implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Base retained inverse owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Base retained inverse owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Base retained inverse actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required base retained inverse declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate base retained inverse public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported base retained inverse public head: {name}"
      if isPrivateName name then
        throwError m!"Required base retained inverse head is private: {name}"
      unless names.contains name do
        throwError m!"Required base retained inverse head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required base retained inverse head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong base retained inverse declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive base retained inverse axiom in {name}: {axiomName}"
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
      logInfo m!"BASE_STAGE_RETAINED_INVERSE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"BASE_STAGE_RETAINED_INVERSE_ORIGIN {summary.compress}"
