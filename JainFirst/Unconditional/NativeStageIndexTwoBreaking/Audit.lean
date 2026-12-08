module

public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Index
public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles
public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Main
public import JainFirst.Unconditional.NativeStageIndexTwoBreaking.Consumer
import all JainFirst.Unconditional.NativeStageIndexTwoBreaking.Index
import all JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles
import all JainFirst.Unconditional.NativeStageIndexTwoBreaking.Main
import all JainFirst.Unconditional.NativeStageIndexTwoBreaking.Consumer
import Lean

/-!
# Exhaustive actual-origin audit of retained proper-stage index-two breaking

Every declaration actually originating in the three implementation modules
and the independent original-action consumer is recursively checked.  This
includes private helpers, generated declarations, the result structure and
all of its projections and recursors.  The explicit public API inventory
also checks export visibility, declaration kind and actual module ownership.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted as recursive
axioms; neither the geometric convergence nor any target index conclusion
is installed as an axiom or provided as a consumer hypothesis.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Index,
    `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles,
    `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Main,
    `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Consumer]
  -- The Bool is true for theorem declarations and false for the result structure.
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.fixedIndex_source_energy_eq,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Index, true),
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.profile_index_two_data,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Index, true),
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.RetainedProfileBreaking,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles, false),
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.RetainedProfileBreaking.converges,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles, true),
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.exists_retainedProfileBreaking,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Profiles, true),
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.RetainedProfileBreaking.level_index_eq,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Main, true),
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.exists_indexTwo_retained_breaking,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Main, true),
    (`JainFirst.Unconditional.NativeStageIndexTwoBreaking.Consumer.original_action_on_arbitrary_retained_profiles,
      `JainFirst.Unconditional.NativeStageIndexTwoBreaking.Consumer, true)]
  unless owners.size == 4 && required.size == 8 do
    throwError "Stage index-two audit must check four actual origins and eight explicit public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate stage index-two actual origin: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing stage index-two actual origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Stage index-two origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Stage index-two origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty stage index-two actual-origin inventory: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, isTheorem) in ownerRequired do
      if seenRequired.contains name then
        throwError m!"Duplicate stage index-two required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported stage index-two public head: {name}"
      if isPrivateName name then
        throwError m!"Required stage index-two public head is private: {name}"
      unless names.contains name do
        throwError m!"Required stage index-two public head has the wrong actual origin: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
        unless isTheorem do
          throwError m!"Required stage index-two result structure is a theorem: {name}"
      | some (.inductInfo _) =>
        if isTheorem then
          throwError m!"Required stage index-two theorem is an inductive declaration: {name}"
      | _ => throwError m!"Unexpected stage index-two public declaration kind: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive stage index-two axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun row ↦ row.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_STAGE_INDEX_TWO_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson ownerRequired.size)]
    logInfo m!"NATIVE_STAGE_INDEX_TWO_ORIGIN {summary.compress}"
  unless seenRequired.size == required.size do
    throwError "Stage index-two required-public inventory contains an unrecognized origin"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_STAGE_INDEX_TWO_SUMMARY {summary.compress}"
