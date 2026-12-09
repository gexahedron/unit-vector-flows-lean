module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightCore
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightTrine
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightStage
import all JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution
import all JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback
import all JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightCore
import all JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightTrine
import all JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightStage
import Lean

/-! Exhaustive actual-origin/private/generated, public-interface, kind, closed-type fingerprint and recursive Std3 audit of the original given-boundary weight action. Pretty-printed type views may be abbreviated; the source-complete declarations and transparent definitions remain the independent contract authority. These five existing mathematical sources are unchanged. Compiler/audit results require separate original-contract and artifact acceptance. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution,
    `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback,
    `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightCore,
    `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightTrine,
    `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightStage]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.nativeClassCoefficient,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution, "definition"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.nativeClassCoefficient_add,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution, "theorem"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveNativeWeightedClassContribution,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution, "definition"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.orderedNativeWeightedClassContribution,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution, "definition"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveNativeWeightedClassContribution_eq_ordered,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution, "theorem"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trineRetainedClassCharacter,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback, "definition"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trineRetainedClassCharacter_orbit,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback, "theorem"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageRetainedClassCharacter,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback, "definition"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageRetainedClassCharacter_orbit,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback, "theorem"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.NativePositiveBoundaryWeight,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightCore, "definition"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.nativePositiveBoundaryWeight_of_fullConverges,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightCore, "theorem"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_actual_broken_boundary_native_weight,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightTrine, "theorem"),
    (`JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_actual_broken_boundary_native_weight,
      `JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightStage, "theorem")]
  unless owners.size == 5 do
    throwError "Given boundary weights require five implementation owners"
  unless required.size == 13 do
    throwError "Given boundary weights require thirteen public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 7 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 6 do
    throwError "Given boundary weights require seven theorems and six definitions"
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
      throwError m!"Duplicate given broken-boundary weight implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing given broken-boundary weight implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Given broken-boundary weight owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Given broken-boundary weight owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Given broken-boundary weight owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeClassFibreBrokenAcceptance." then
      unless owners.contains imp.module do
        throwError m!"Imported given broken-boundary weight source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate given broken-boundary weight required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required given broken-boundary weight head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported given broken-boundary weight public head: {name}"
    if isPrivateName name then
      throwError m!"Required given broken-boundary weight public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required given broken-boundary weight head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required given broken-boundary weight head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required given broken-boundary weight head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required given broken-boundary weight head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required given broken-boundary weight head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"GIVEN_BOUNDARY_WEIGHT_PUBLIC {row.compress}"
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
      throwError m!"Given broken-boundary weight actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Given broken-boundary weight actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive given broken-boundary weight axiom in {name}: {axiomName}"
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
      logInfo m!"GIVEN_BOUNDARY_WEIGHT_AXIOMS {row.compress}"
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
    logInfo m!"GIVEN_BOUNDARY_WEIGHT_ORIGIN {summary.compress}"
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
  logInfo m!"GIVEN_BOUNDARY_WEIGHT_TOTAL {summary.compress}"
