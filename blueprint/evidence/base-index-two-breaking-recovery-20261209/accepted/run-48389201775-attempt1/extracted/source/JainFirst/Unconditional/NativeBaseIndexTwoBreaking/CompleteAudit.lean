module

public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.KernelBound
import all JainFirst.Unconditional.NativeBaseIndexTwoBreaking.KernelBound
public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Isolation
import all JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Isolation
public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Smooth
import all JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Smooth
public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Profiles
import all JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Profiles
public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Main
import all JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Main
public import JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer
import all JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer
import Lean

/-! Supplemental complete acceptance audit, preserving the historical five-owner audit.

Exhaustive actual-origin, public-head/kind and recursive standard-three-axiom audit
of the retained base-stage breaking and original native isolation construction.
Every private and generated originating declaration in all six implementation
origins, including the independent consumer, is included. This checks
strip-level breaking, not native compactification topology or collars. -/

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
    (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.KernelBound, #[
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.baseExterior_ker_finrank_le_of_retained_index, "theorem")]),
    (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Isolation, #[
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.isolated_at_strip_of_kernel_le_one, "theorem"),
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.baseStage_isolated_of_retained_index_one, "theorem")]),
    (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Smooth, #[
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.ConvergesWithShifts, "definition"),
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.ConvergesWithShifts.convergesWithoutBubbles, "theorem")]),
    (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Profiles, #[
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.orderedProfiles_brokenStrip, "theorem")]),
    (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Main, #[
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.retainedIndex, "definition"),
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.retainedIndex_eq_baseIndex, "theorem"),
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.base_selected_profiles_index_two, "theorem"),
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.base_indexTwo_breaking_of_orderedProfiles, "theorem"),
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.base_requiredIndex_two_breaking, "theorem")]),
    (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer, #[
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer.selected_profiles_give_native_breaking, "theorem"),
      (`JainFirst.Unconditional.NativeBaseIndexTwoBreaking.Consumer.required_index_one_isolated, "theorem")])]
  unless expected.size == 6 do
    throwError "Retained base index-two breaking audit must check six implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 13 do
    throwError "Retained base index-two breaking audit must check 13 public heads"
  let ownerNames := expected.map Prod.fst
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeBaseIndexTwoBreaking." then
      unless ownerNames.contains imp.module do
        throwError m!"Base breaking implementation import missing from complete origin inventory: {imp.module}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  let mut allObservedAxioms : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate retained base index-two breaking implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Retained base index-two breaking owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained base index-two breaking implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained base index-two breaking owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained base index-two breaking owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Retained base index-two breaking actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required retained base index-two breaking declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate retained base index-two breaking public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported retained base index-two breaking public head: {name}"
      if isPrivateName name then
        throwError m!"Required retained base index-two breaking head is private: {name}"
      unless names.contains name do
        throwError m!"Required retained base index-two breaking head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required retained base index-two breaking head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong retained base index-two breaking declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained base index-two breaking axiom in {name}: {axiomName}"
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
      logInfo m!"RETAINED_BASE_INDEX_TWO_COMPLETE_AXIOMS {row.compress}"
    declarationCount := declarationCount + names.size
    privateCount := privateCount + (names.filter isPrivateName).size
    for axiomName in observedAxioms do
      unless allObservedAxioms.contains axiomName do
        allObservedAxioms := allObservedAxioms.push axiomName
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RETAINED_BASE_INDEX_TWO_COMPLETE_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("origins", toJson seenOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((allObservedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RETAINED_BASE_INDEX_TWO_COMPLETE_SUMMARY {summary.compress}"
