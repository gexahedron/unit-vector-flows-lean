module

public import JainFirst.Unconditional.ContinuationCollaredMaslov.NativeSections
public import JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference
public import JainFirst.Unconditional.ContinuationCollaredMaslov.GeometricMaslov
public import JainFirst.Unconditional.ContinuationCollaredMaslov.CappedMaslov
public import JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedApplication
public import JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedRelativeApplication
public import JainFirst.Unconditional.ContinuationCollaredMaslov.Consumer
import all JainFirst.Unconditional.ContinuationCollaredMaslov.NativeSections
import all JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference
import all JainFirst.Unconditional.ContinuationCollaredMaslov.GeometricMaslov
import all JainFirst.Unconditional.ContinuationCollaredMaslov.CappedMaslov
import all JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedApplication
import all JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedRelativeApplication
import all JainFirst.Unconditional.ContinuationCollaredMaslov.Consumer
import Lean

/-! Exhaustive actual-origin and recursive-axiom audit of the geometric collared
Maslov contribution, including every private/generated declaration and the
independent expanded original-contract consumer. Only propext, Classical.choice
and Quot.sound are allowed. Compilation does not replace geometric/evidence review. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationCollaredMaslov.NativeSections, #[
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.discMaslov_eq_of_plane_eq, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.maslov_eq_of_plane_eq, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.exists_originalCollaredNativeSections, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.originalCollaredNativeSections, "definition"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.originalCollaredNativeSections_lower, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.originalCollaredNativeSections_upper, "theorem")]),
    (`JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference, #[
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.actualCollaredSquare_end_paths_eq, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.actualCollaredClosedDifference, "definition"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.actualCollaredClosedDifference_val, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.actualSewnWholeClass_sub_eq_closedDifference, "theorem")]),
    (`JainFirst.Unconditional.ContinuationCollaredMaslov.GeometricMaslov, #[
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.exists_fullProduct_closed_discMaslovSum, "theorem")]),
    (`JainFirst.Unconditional.ContinuationCollaredMaslov.CappedMaslov, #[
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.exists_actualCollaredDiscMaslovSum, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.cappedWindows_geometricMaslov_eq_original, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.relativeCappedWindows_geometricMaslov_eq_original, "theorem")]),
    (`JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedApplication, #[
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.selectedContinuation_geometricMaslov_of_originalPacketWeight, "theorem")]),
    (`JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedRelativeApplication, #[
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.selectedRelativeContinuation_geometricMaslov_of_originalPacketWeight, "theorem")]),
    (`JainFirst.Unconditional.ContinuationCollaredMaslov.Consumer, #[
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.Consumer.originalMaslov_eq_of_native_tangent_readbacks, "theorem"),
      (`JainFirst.Unconditional.ContinuationCollaredMaslov.Consumer.originalCollared_geometric_contract, "theorem")])]
  unless scopes.size == 7 do
    throwError "Collared Maslov must audit exactly seven implementation origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationCollaredMaslov." then
      unless owners.contains imp.module do
        throwError m!"Imported collared Maslov source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated collared Maslov origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing collared Maslov implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Collared Maslov origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Collared Maslov origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty collared Maslov actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated collared Maslov required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported collared Maslov public head: {name}"
      if isPrivateName name then
        throwError m!"Required collared Maslov head is private: {name}"
      unless names.contains name do
        throwError m!"Required collared Maslov head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing collared Maslov declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating collared Maslov declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive collared Maslov axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"COLLARED_MASLOV_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"COLLARED_MASLOV_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 18 do
    throwError "Collared Maslov must audit exactly 18 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COLLARED_MASLOV_SUMMARY {summary.compress}"
