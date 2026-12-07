module

public import JainFirst.Pairwise.NativeCylindricalRetainedDiagonalTransfer
import all JainFirst.Pairwise.NativeCylindricalRetainedDiagonalTransfer
import Lean

/-! Exhaustive actual-origin/exported-API audit of the actual retained
cylindrical diagonal transfer. The whole one-owner implementation, including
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
    (`JainFirst.Pairwise.NativeCylindricalRetainedDiagonalTransfer, #[
      (`JainFirst.Pairwise.NativeCylindricalRetainedDiagonal.retainedBaseline_eq_memberSharedData, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalRetainedDiagonal.retainedEndFamily, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalRetainedDiagonal.retainedEndFamily_data, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalRetainedDiagonal.retained_productFrame_window, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalRetainedDiagonal.retained_endsJointFredholm, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalRetainedDiagonal.retainedDiagonalTransfer, "theorem")])]
  unless expected.size == 1 do
    throwError "Retained diagonal audit must check one implementation owner"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 6 do
    throwError "Retained diagonal audit must check six required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 5 do
    throwError "Retained diagonal audit must require five theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 0 do
    throwError "Retained diagonal audit expects no public inductive head"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 1 do
    throwError "Retained diagonal audit must require one definition"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate retained cylindrical diagonal transfer implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Retained cylindrical diagonal transfer owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained cylindrical diagonal transfer implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained cylindrical diagonal transfer owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained cylindrical diagonal transfer owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Retained cylindrical diagonal transfer actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required retained cylindrical diagonal transfer declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate retained cylindrical diagonal transfer public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported retained cylindrical diagonal transfer public head: {name}"
      if isPrivateName name then
        throwError m!"Required retained cylindrical diagonal transfer head is private: {name}"
      unless names.contains name do
        throwError m!"Required retained cylindrical diagonal transfer head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required retained cylindrical diagonal transfer head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong retained cylindrical diagonal transfer declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained cylindrical diagonal transfer axiom in {name}: {axiomName}"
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
      logInfo m!"RETAINED_DIAGONAL_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RETAINED_DIAGONAL_ORIGIN {summary.compress}"
