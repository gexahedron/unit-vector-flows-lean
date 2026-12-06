module

public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryCore
public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryGraph
public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryTrine
public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryMonomials
public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryFaces
import all JainFirst.Pairwise.NativeOrdinaryDiscBoundaryCore
import all JainFirst.Pairwise.NativeOrdinaryDiscBoundaryGraph
import all JainFirst.Pairwise.NativeOrdinaryDiscBoundaryTrine
import all JainFirst.Pairwise.NativeOrdinaryDiscBoundaryMonomials
import all JainFirst.Pairwise.NativeOrdinaryDiscBoundaryFaces
import Lean

/-! Exhaustive actual-origin, exported-head, declaration-kind and recursive
standard-axiom audit of the actual ordinary and local-trine disc attachments.
Every private/generated declaration in all five implementation origins is
checked. No supporting-origin or prospective declaration list receives credit. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeOrdinaryDiscBoundaryCore, #[
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.markedAtOne, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.markedAtOne_map, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.markedAtOne_mark, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.fibreAtNode, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.fibreAtNode_class, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.fibreAtNode_representative, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryDiscBoundaryGraph, #[
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.boundaryBrane, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.boundaryMaslov, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.boundaryBrane_evaluate, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.boundaryFibre_finite, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.principalNode, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.principalNode_val, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDisc_maslov_two, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDiscFibre, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDiscFibre_class, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDisc_source_coefficient, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.selected_indexTwo_disc_coefficient, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryDiscBoundaryTrine, #[
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.trinePrincipalNode, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.trinePrincipalNode_val, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.trineFirstDisc_maslov_two, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.trineFirstDiscFibre, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.trineFirstDiscFibre_class, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.trineFirstDisc_source_coefficient, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.exists_trineFirstDisc_coefficient, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryDiscBoundaryMonomials, #[
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.lowerRoundFibreEquiv, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.lowerRoundFibreEquiv_class, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.upperRoundFibreEquiv, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.upperRoundFibreEquiv_class, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstLowerDisc_source_monomial, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstUpperDisc_source_monomial, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryDiscBoundaryFaces, #[
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDisc_input_node, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDiscBoundaryFace, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDiscBoundaryFace_class, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDisc_source_boundaryClass, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryDiscBoundary.firstDisc_source_boundaryWeight, "theorem")])]
  unless owners.size == 5 do
    throwError "Ordinary disc-boundary audit requires exactly five implementation origins"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let kind : ConstantInfo → String
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary disc-boundary owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary disc-boundary owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary disc-boundary owner must be directly public-imported: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary disc-boundary owner must be directly import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty ordinary disc-boundary actual-origin inventory: {owner}"
    for (name, expectedKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate ordinary disc-boundary required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported ordinary disc-boundary public head: {name}"
      if isPrivateName name then
        throwError m!"Required ordinary disc-boundary head is private: {name}"
      unless names.contains name do
        throwError m!"Ordinary disc-boundary head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some ci =>
        unless kind ci == expectedKind do
          throwError m!"Wrong ordinary disc-boundary declaration kind for {name}: {kind ci}"
      | none => throwError m!"Missing ordinary disc-boundary declaration: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary disc-boundary axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ORDINARY_DISC_BOUNDARY_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ORDINARY_DISC_BOUNDARY_ORIGIN {summary.compress}"
  unless seenRequired.size == 35 do
    throwError "Ordinary disc-boundary audit must check thirty-five explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_DISC_BOUNDARY_SUMMARY {summary.compress}"
