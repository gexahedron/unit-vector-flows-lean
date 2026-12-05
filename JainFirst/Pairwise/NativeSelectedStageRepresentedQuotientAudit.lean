module

public import JainFirst.Pairwise.NativeSelectedStagePhaseKernel
import all JainFirst.Pairwise.NativeSelectedStagePhaseKernel
public import JainFirst.Pairwise.NativeSelectedStageActualPhase
import all JainFirst.Pairwise.NativeSelectedStageActualPhase
public import JainFirst.Pairwise.NativeSelectedStageRepresentedQuotient
import all JainFirst.Pairwise.NativeSelectedStageRepresentedQuotient
import Lean

/-! Exhaustive actual-origin and exported-API audit for the represented
phase-zero carrier of the unchanged selected section and original native
translation quotient. All private/generated declarations are included;
recursive axioms are restricted to the standard three. -/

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
    (`JainFirst.Pairwise.NativeSelectedStagePhaseKernel, #[
      (`JainFirst.Pairwise.NativeSelectedStageQuotient.exists_phaseKernel, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageActualPhase, #[
      (`JainFirst.Pairwise.NativeSelectedStageQuotient.ActualPhase, "inductive"),
      (`JainFirst.Pairwise.NativeSelectedStageQuotient.exists_actualPhase, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageRepresentedQuotient, #[
      (`JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_representedQuotient, "theorem")])]
  unless expected.size == 3 do
    throwError "Selected represented quotient audit must check exactly three implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 4 do
    throwError "Selected represented quotient audit must check exactly four required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 3 do
    throwError "Selected represented quotient audit must require exactly three theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 1 do
    throwError "Selected represented quotient audit must require exactly one phase structure"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate selected represented quotient implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Selected represented quotient owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing selected represented quotient implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Selected represented quotient owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Selected represented quotient owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Selected represented quotient actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive"].contains expectedKind do
        throwError m!"Unsupported required selected represented quotient declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate selected represented quotient public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported selected represented quotient public head: {name}"
      if isPrivateName name then
        throwError m!"Required selected represented quotient head is private: {name}"
      unless names.contains name do
        throwError m!"Required selected represented quotient head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required selected represented quotient head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong selected represented quotient declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive selected represented quotient axiom in {name}: {axiomName}"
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
      logInfo m!"SELECTED_REPRESENTED_QUOTIENT_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"SELECTED_REPRESENTED_QUOTIENT_ORIGIN {summary.compress}"
