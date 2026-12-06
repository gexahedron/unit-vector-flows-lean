module

public import JainFirst.Pairwise.NativeTrineRestoredEquationModel
public import JainFirst.Pairwise.NativeTrineRestoredEquationReadout
public import JainFirst.Pairwise.NativeTrineRestoredEquation
import all JainFirst.Pairwise.NativeTrineRestoredEquationModel
import all JainFirst.Pairwise.NativeTrineRestoredEquationReadout
import all JainFirst.Pairwise.NativeTrineRestoredEquation
import Lean

/-! Exhaustive actual-origin/exported-API audit of the actual full
restored trine equation continuity. The whole three-owner implementation, including
all private/generated declarations, is recursively Std3-only. Exact source,
compiler, current direct imports and strict stdout are bound externally. -/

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
    (`JainFirst.Pairwise.NativeTrineRestoredEquationModel, #[
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.equation, "definition"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.continuousOn_equation, "theorem"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.equation_ae, "theorem"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.exists_local_common_ball, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRestoredEquationReadout, #[
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.rawReader, "definition"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.continuous_rawReader, "theorem"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.rawReader_eq, "theorem"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.valueReader, "definition"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.continuous_valueReader, "theorem"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.valueReader_ae, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRestoredEquation, #[
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.restoredEquation, "definition"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.LocalEquationContinuity, "definition"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.exists_continuous_restoredEquation_ray, "theorem"),
      (`JainFirst.Pairwise.NativeTrineRestoredEquation.exists_finite_continuous_restoredEquation_ray, "theorem")])]
  unless expected.size == 3 do
    throwError "Restored equation audit must check three implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 14 do
    throwError "Restored equation audit must check fourteen required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 9 do
    throwError "Restored equation audit must require nine theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 0 do
    throwError "Restored equation audit expects no public inductive head"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 5 do
    throwError "Restored equation audit must require five definitions"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate restored trine equation implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Restored trine equation owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing restored trine equation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Restored trine equation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Restored trine equation owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Restored trine equation actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required restored trine equation declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate restored trine equation public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported restored trine equation public head: {name}"
      if isPrivateName name then
        throwError m!"Required restored trine equation head is private: {name}"
      unless names.contains name do
        throwError m!"Required restored trine equation head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required restored trine equation head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong restored trine equation declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive restored trine equation axiom in {name}: {axiomName}"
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
      logInfo m!"TRINE_RESTORED_EQUATION_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"TRINE_RESTORED_EQUATION_ORIGIN {summary.compress}"
