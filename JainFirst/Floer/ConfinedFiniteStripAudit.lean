module

public import JainFirst.Floer.ConfinedFiniteStripSewnClass
public import JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass
import all JainFirst.Floer.ConfinedFiniteStripSewnClass
import all JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass
import Lean

/-!
Exhaustive actual-origin, explicit exported-theorem and recursive standard-three
axiom audit of confined finite sewing and physical-neck integral class conservation. Every private/generated originating declaration is included.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.ConfinedFiniteStripSewnClass, #[
      `JainFirst.Floer.Strip.exists_pos_polygonClass_eq_sum_of_close_sewn_clocks_on_compact]),
    (`JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass, #[
      `JainFirst.Floer.Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks_on_compact])]
  unless owners.size == 2 do
    throwError "Confined finite-strip audit must have exactly two implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate confined finite-strip owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing confined finite-strip implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Confined finite-strip owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Confined finite-strip owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty confined finite-strip actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate confined finite-strip required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported confined finite-strip public head: {name}"
      if isPrivateName name then
        throwError m!"Confined finite-strip required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Confined finite-strip public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Confined finite-strip required-public head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive confined finite-strip axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONFINED_FINITE_STRIP_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONFINED_FINITE_STRIP_ORIGIN {summary.compress}"
  unless seenRequired.size == 2 do
    throwError "Confined finite-strip audit must check exactly 2 explicit public theorems"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONFINED_FINITE_STRIP_SUMMARY {summary.compress}"
