module

public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Principal
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.FaceData
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.GaugeAnalytic
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.EquationDisc
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Root
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main
public import JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check
import all JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Principal
import all JainFirst.Unconditional.NativeTrineCriticalNativeLimit.FaceData
import all JainFirst.Unconditional.NativeTrineCriticalNativeLimit.GaugeAnalytic
import all JainFirst.Unconditional.NativeTrineCriticalNativeLimit.EquationDisc
import all JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Root
import all JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main
import all JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check
import Lean

/-!
# Exhaustive actual-origin audit of the same-profile critical native disc limit

All seven implementation origins are inventoried, including private helpers,
structure projections and generated names. Required public heads must be
exported with the listed actual origin and declaration kind. Each elaborated
public type is emitted, and every owned declaration is recursively checked
against exactly `propext`, `Classical.choice`, `Quot.sound`. Mathematical
acceptance and artifact qualification are separate evidence obligations.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Principal,
    `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.FaceData,
    `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.GaugeAnalytic,
    `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.EquationDisc,
    `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Root,
    `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main,
    `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.critical_windowEnergySmall,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Principal, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.critical_principalLimit,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Principal, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.critical_principalLimit_subsequence,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Principal, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.exists_literalFaceRepresentative,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.FaceData, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.literalFaceRepresentative_fibre_class,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.FaceData, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.equationConverges_levelGauge_on,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.GaugeAnalytic, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.CanonicalExternalEnds,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.GaugeAnalytic, "definition"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.canonicalExternalEnds_discBuilding,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.GaugeAnalytic, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.equationConverges_boundaryWindow,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.EquationDisc, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.trine_equationConverges_boundaryWindow,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.EquationDisc, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.critical_rootClauses,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Root, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.CriticalNativeLimit,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main, "definition"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.exists_criticalNativeLimit,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.originalStationaryBubbles,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main, "definition"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.CriticalNativeLimit.full_converges,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Main, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check.literal_physical_witness_native_limit,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check.same_profile_classified_native_limit,
      `JainFirst.Unconditional.NativeTrineCriticalNativeLimit.Check, "theorem")]
  unless owners.size == 7 do
    throwError "Critical native disc limit audit requires seven implementation owners"
  unless required.size == 17 do
    throwError "Critical native disc limit audit requires seventeen public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 14 do
    throwError "Critical native disc limit audit requires fourteen public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 3 do
    throwError "Critical native disc limit audit requires three public definitions"
  unless (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 do
    throwError "Critical native disc limit audit requires no public inductive heads"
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
      throwError m!"Duplicate critical native disc limit implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing critical native disc limit implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Critical native disc limit owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Critical native disc limit owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Critical native disc limit owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeTrineCriticalNativeLimit." then
      unless owners.contains imp.module do
        throwError m!"Imported critical native disc limit source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate critical native disc limit required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required critical native disc limit head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported critical native disc limit public head: {name}"
    if isPrivateName name then
      throwError m!"Required critical native disc limit public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required critical native disc limit head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required critical native disc limit head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required critical native disc limit head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required critical native disc limit head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required critical native disc limit head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"TRINE_CRITICAL_NATIVE_LIMIT_PUBLIC {row.compress}"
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
      throwError m!"Critical native disc limit actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Critical native disc limit actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive critical native disc limit axiom in {name}: {axiomName}"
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
      logInfo m!"TRINE_CRITICAL_NATIVE_LIMIT_AXIOMS {row.compress}"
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
    logInfo m!"TRINE_CRITICAL_NATIVE_LIMIT_ORIGIN {summary.compress}"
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
  logInfo m!"TRINE_CRITICAL_NATIVE_LIMIT_TOTAL {summary.compress}"
