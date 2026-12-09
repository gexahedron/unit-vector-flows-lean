module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient
import Lean

/-!
# Classify a given index-two bubbled limit

Exhaustive actual-origin audit of the seven original classifier/shared-witness
modules. All twelve source public heads and sixteen source-spelled field
projections have exact owner, public export and kernel-kind expectations.
Every other private, local or generated originating declaration is enumerated
without a namespace-name filter and recursively checked against Std3.

This concerns the supplied B and its original ParametrizedConverges witness,
including all ordinary stages and local S. NativeOneDiscShape retains the same
A.principal/disc/node/marks with either root orientation. No canonical face,
outgoing-root anchoring or unfinished disc-limits premise is introduced.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper,
    `JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase,
    `JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine,
    `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning,
    `JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords,
    `JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks,
    `JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper.proper_given_bubbled_limit_is_original_stationary_disc, `JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedProper, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase.base_given_bubbled_limit_is_original_stationary_disc, `JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedBase, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine.trine_given_bubbled_limit_is_original_stationary_disc, `JainFirst.Unconditional.DesignatedDiscLimitClassification.RetainedTrine, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "inductive"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.native_prune_saturated_bubbled_limit, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.original_outgoing_incoming, `JainFirst.Unconditional.DesignatedDiscLimitClassification.OneDiscOriginalChords, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.raw_unary_stationary_surface_map, `JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.actual_stationary_disc_attachment_evaluates_original_endpoint, `JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubble_nonempty_iff_of_original_geometric_relation, `JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.HasNativeBubbles, `JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient, "definition"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.hasNativeBubbles_mk, `JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.fullConverges_actual_bubbled_representative, `JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.principal, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "definition"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.strip, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "definition"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.main_energy_zero, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.disc_component, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.edge, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "definition"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.main_mark, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "definition"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.disc_mark, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "definition"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.main_mark_boundary, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.disc_mark_boundary, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.original_orientation, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.native_mark_value, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.inherited_label, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.only_vertices, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.one_edge, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.unchanged_energy, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem"),
    (`JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeOneDiscShape.unchanged_integral_class, `JainFirst.Unconditional.DesignatedDiscLimitClassification.NativePruning, "theorem")]
  unless owners.size == 7 do
    throwError "Given index-two bubbled-shape audit requires seven implementation owners"
  unless required.size == 28 do
    throwError "Given index-two bubbled-shape audit requires twenty-eight public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 21 do
    throwError "Given index-two bubbled-shape audit requires twenty-one public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 6 do
    throwError "Given index-two bubbled-shape audit requires six public definitions"
  unless (required.filter (fun row ↦ row.2.2 == "inductive")).size == 1 do
    throwError "Given index-two bubbled-shape audit requires one public inductive head"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate given index-two bubbled-shape implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing given index-two bubbled-shape implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Given index-two bubbled-shape owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Given index-two bubbled-shape owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Given index-two bubbled-shape owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.DesignatedDiscLimitClassification." then
      unless owners.contains imp.module do
        throwError m!"Imported given index-two bubbled-shape source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate given index-two bubbled-shape required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required given index-two bubbled-shape head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported given index-two bubbled-shape public head: {name}"
    if isPrivateName name then
      throwError m!"Required given index-two bubbled-shape public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required given index-two bubbled-shape head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required given index-two bubbled-shape head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required given index-two bubbled-shape head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required given index-two bubbled-shape head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required given index-two bubbled-shape head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"GIVEN_BUBBLED_SHAPE_PUBLIC {row.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Given index-two bubbled-shape actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Given index-two bubbled-shape actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive given index-two bubbled-shape axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"GIVEN_BUBBLED_SHAPE_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"GIVEN_BUBBLED_SHAPE_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GIVEN_BUBBLED_SHAPE_TOTAL {summary.compress}"
