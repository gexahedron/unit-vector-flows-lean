module

public import JainFirst.Pairwise.NativeOrdinaryCoherentApplications
import all JainFirst.Pairwise.NativeOrdinaryCoherentApplications
import Lean

/-!
Exhaustive actual-origin and recursive axiom audit for the applications of
the literal coherent ordinary-stage family. Every originating declaration,
including private and generated declarations, is checked recursively. The
thirteen required exported heads must belong to this implementation module:
one native recovery definition and twelve theorems of their declared kinds.
The audit does not replace the mathematical full-contract review.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeOrdinaryCoherentApplications
  let definitions : Array Name := #[
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.nativeStrip]
  let theorems : Array Name := #[
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.nativeStrip_eq,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.nativeStrip_map,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.smoothRecovery,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.physicalEquation,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.finiteEnergy,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.physicalJets,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.exists_invariantNeck,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.nonstationarity,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.classAddition,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.totalEnergy,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.recoveryProperties,
    `JainFirst.Pairwise.NativeOrdinaryCoherentApplications.exists_applications]
  let required := definitions ++ theorems
  unless definitions.size == 1 && theorems.size == 12 && required.size == 13 do
    throwError "Ordinary coherent applications audit must check one definition and twelve theorems"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing ordinary coherent applications implementation origin"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Ordinary coherent applications origin must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Ordinary coherent applications origin must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Empty ordinary coherent applications actual-origin inventory"
  for name in required do
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported ordinary coherent applications public head: {name}"
    if isPrivateName name then
      throwError m!"Required ordinary coherent applications head is private: {name}"
    unless names.contains name do
      throwError m!"Required ordinary coherent applications head has the wrong actual owner: {name}"
    if definitions.contains name then
      match fullEnv.find? name with
      | some (.defnInfo _) => pure ()
      | _ => throwError m!"Required ordinary coherent applications head is not a definition: {name}"
    else
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required ordinary coherent applications head is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive ordinary coherent applications axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (required.contains name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"NATIVE_ORDINARY_COHERENT_APPLICATIONS_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("origins", toJson (1 : Nat)),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("required_definitions", toJson definitions.size),
    ("required_theorems", toJson theorems.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_ORDINARY_COHERENT_APPLICATIONS_SUMMARY {summary.compress}"
