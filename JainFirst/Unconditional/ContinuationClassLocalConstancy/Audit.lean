module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Radial
import all JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Radial
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
import all JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessRegion
import all JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessRegion
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessClass
import all JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessClass
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback
import all JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessMoving
import all JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessMoving
public import JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology
import all JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology
public import JainFirst.Unconditional.ContinuationClassLocalConstancy.Main
import all JainFirst.Unconditional.ContinuationClassLocalConstancy.Main
public import JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer
import all JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer
import Lean

/-! Exhaustive actual-origin audit of the six unchanged geometric implementations,
new topology and all-paper attachment, and independent original-contract consumer.
Every private/generated originating declaration is inspected recursively. The
explicit public inventory checks origin, visibility, declaration kind and closed
elaborated types; raw expression trees preserve complete type data for review.
Only propext, Classical.choice and Quot.sound are permitted. -/

open Lean Elab Command

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs true
set_option maxHeartbeats 3200000

/-- Remove generated indentation while retaining every representation text fragment. -/
private def continuationClassConstancyAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => continuationClassConstancyAuditEraseIndent f
  | .append f g =>
      .append (continuationClassConstancyAuditEraseIndent f)
        (continuationClassConstancyAuditEraseIndent g)
  | .group f behavior => .group (continuationClassConstancyAuditEraseIndent f) behavior
  | .tag n f => .tag n (continuationClassConstancyAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Radial,
    `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class,
    `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessRegion,
    `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessClass,
    `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback,
    `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessMoving,
    `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology,
    `JainFirst.Unconditional.ContinuationClassLocalConstancy.Main,
    `JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.radial_mem_region,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Radial, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_radial_native_homotopy,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Radial, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.signedSquareClass_eq_of_regional_native_readout,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_neighborhood_of_retained_regular_witness,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessRegion, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_signedClass_neighborhood_of_regularAt,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessClass, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_polygonClass_neighborhood_of_regularAt,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_native_coefficientView_class_neighborhood_of_regularAt,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.exists_retainedK_coefficientClass_neighborhood_of_regularAt,
      `JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessMoving, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.nativeTopology,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology, "definition"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.NativeClassLocallyConstant,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology, "definition"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.nativeClassLocallyConstant_of_neighborhoods,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.locallyConstant_of_continuous_native_readout,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.nativeClassLocallyConstant_restrict,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.nativeClassLocallyConstant_indexOne,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.fixedPair_polygonClass_locallyConstant,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Topology, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.PaperClassLocallyConstant,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Main, "definition"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.paperClassLocallyConstant_of_same_regularMember,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.same_selected_parameter_has_localConstant_classes,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer.HasRetainedIndexOneWitness,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer, "definition"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer.original_fixedPair_indexOne_fibre,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer.exists_original_regular_parameter_with_class_constancy,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer.original_selected_moving_indexOne_fibre,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer.original_selected_moving_full_readback,
      `JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer, "theorem")]
  unless owners.size == 9 && required.size == 23 do
    throwError "Continuation class audit requires nine origins and 23 public heads"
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
      throwError m!"Duplicate continuation-class implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-class implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-class owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-class owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-class owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationClassLocalConstancy." ||
        imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationNativeClassLocalConstancy." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-class source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-class required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-class head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-class public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-class public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-class head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-class head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-class head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-class head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-class head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (continuationClassConstancyAuditEraseIndent (← Meta.ppExpr info.type)).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType),
        ("raw_type", toJson ((continuationClassConstancyAuditEraseIndent (repr info.type)).pretty))]
      logInfo m!"CONTINUATION_CLASS_CONSTANCY_PUBLIC {row.compress}"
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
      throwError m!"Continuation-class actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-class actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-class axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_CLASS_CONSTANCY_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_CLASS_CONSTANCY_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_CLASS_CONSTANCY_TOTAL {summary.compress}"
