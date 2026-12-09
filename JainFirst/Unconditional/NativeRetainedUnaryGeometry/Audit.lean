module

public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
import Lean

/-! Exhaustive actual-origin, public-head/kind and recursive standard-three-axiom audit
of the exact retained ordinary-stage and local-S unary realizations. Every private
and generated originating declaration is included. This is not a compactification,
regularity, geometric boundary-classification or index-parity claim. -/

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
    (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core, #[
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.geometry, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.geometry_pairData, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.markedStripData, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.quotientHomeomorph, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.realization, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.strip, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.quotientHomeomorph_apply, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.strip_readback, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.componentStable, "theorem")]),
    (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage, #[
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.geometry, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.pairData, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.markedStripData, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.label_closed, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.quotientHomeomorph, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.realization, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.boundaryStructure, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.lower_structure, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.upper_structure, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.boundaryMaslov, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.lower_maslov, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.upper_maslov, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.class_transport, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.toStrip, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.readback, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.quotientHomeomorph_apply, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage.componentStable, "theorem")]),
    (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine, #[
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.geometry, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.pairData, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.markedStripData, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.label_closed, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.quotientHomeomorph, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.realization, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.boundaryStructure, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.lower_structure, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.upper_structure, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.boundaryMaslov, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.boundaryMaslov_actual, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.lower_maslov, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.class_transport, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.toStrip, "definition"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.readback, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.quotientHomeomorph_apply, "theorem"),
      (`JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine.componentStable, "theorem")])]
  unless expected.size == 3 do
    throwError "Retained unary geometry audit must check three implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 43 do
    throwError "Retained unary geometry audit must check 43 public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate retained unary geometry implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Retained unary geometry owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained unary geometry implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained unary geometry owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained unary geometry owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Retained unary geometry actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required retained unary geometry declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate retained unary geometry public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported retained unary geometry public head: {name}"
      if isPrivateName name then
        throwError m!"Required retained unary geometry head is private: {name}"
      unless names.contains name do
        throwError m!"Required retained unary geometry head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required retained unary geometry head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong retained unary geometry declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained unary geometry axiom in {name}: {axiomName}"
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
      logInfo m!"RETAINED_UNARY_GEOMETRY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RETAINED_UNARY_GEOMETRY_ORIGIN {summary.compress}"
