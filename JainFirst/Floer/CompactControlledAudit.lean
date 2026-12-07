module

public import JainFirst.Floer.CompactControlledSquareHomotopy
public import JainFirst.Floer.CompactControlledEmbeddedRetracts
import all JainFirst.Floer.CompactControlledSquareHomotopy
import all JainFirst.Floer.CompactControlledEmbeddedRetracts
import Lean

/-!
Exhaustive actual-origin, explicit exported-theorem and recursive standard-three
axiom audit of compact-controlled labelled homotopies and noncompact embedded
retractions. Every private/generated originating declaration is included.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.CompactControlledSquareHomotopy, #[
      `JainFirst.Floer.SquareNeighborhoodRetracts.exists_pos_fixed_end_homotopy_on_compact]),
    (`JainFirst.Floer.CompactControlledEmbeddedRetracts, #[
      `JainFirst.Floer.exists_squareNeighborhoodRetracts_of_ambientEmbedding,
      `JainFirst.Floer.nonempty_squareNeighborhoodRetracts_of_ambientEmbedding])]
  unless owners.size == 2 do
    throwError "Compact-controlled audit must have exactly two implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate compact-controlled owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing compact-controlled implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Compact-controlled owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Compact-controlled owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty compact-controlled actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate compact-controlled required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported compact-controlled public head: {name}"
      if isPrivateName name then
        throwError m!"Compact-controlled required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Compact-controlled public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Compact-controlled required-public head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive compact-controlled axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"COMPACT_CONTROLLED_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"COMPACT_CONTROLLED_ORIGIN {summary.compress}"
  unless seenRequired.size == 3 do
    throwError "Compact-controlled audit must check exactly 3 explicit public theorems"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_CONTROLLED_SUMMARY {summary.compress}"
