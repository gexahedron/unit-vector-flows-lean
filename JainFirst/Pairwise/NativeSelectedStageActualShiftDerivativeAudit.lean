module

public import JainFirst.Pairwise.NativeSelectedStageShiftRecoveryVelocity
public import JainFirst.Pairwise.NativeSelectedStageRawShiftDerivative
public import JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
import all JainFirst.Pairwise.NativeSelectedStageShiftRecoveryVelocity
import all JainFirst.Pairwise.NativeSelectedStageRawShiftDerivative
import all JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
import Lean

/-! Exhaustive actual-origin and exported-API audit of the original
selected weighted shift derivative: all three implementation owners,
including every private/generated declaration. Recursive axioms are
restricted to the standard three. Source/current-input bindings and
ancestor-boundary limitations are recorded separately. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let expected : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeSelectedStageShiftRecoveryVelocity, #[
      (`JainFirst.Pairwise.NativeSelectedStageShift.mixedStageRecovery_velocity_eq_frame, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageRawShiftDerivative, #[
      (`JainFirst.Pairwise.NativeSelectedStageShift.exists_mixedStagePhysicalShiftDerivative, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative, #[
      (`JainFirst.Pairwise.NativeSelectedStageShift.selectedShiftLift_hasDerivAt, "theorem")])]
  unless expected.size == 3 do
    throwError "Actual selected shift derivative audit must check exactly three implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 3 do
    throwError "Actual selected shift derivative audit must check exactly three required public heads"
  unless expected.all (fun entry ↦ entry.2.all (fun requirement ↦ requirement.2 == "theorem")) do
    throwError "Actual selected shift derivative audit must require theorem heads only"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate actual selected shift derivative implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Actual selected shift derivative owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing actual selected shift derivative implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Actual selected shift derivative owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Actual selected shift derivative owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Actual selected shift derivative actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless expectedKind == "theorem" do
        throwError m!"Unsupported required actual selected shift derivative declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate actual selected shift derivative public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported actual selected shift derivative public head: {name}"
      if isPrivateName name then
        throwError m!"Required actual selected shift derivative head is private: {name}"
      unless names.contains name do
        throwError m!"Required actual selected shift derivative head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required actual selected shift derivative head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong actual selected shift derivative declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive actual selected shift derivative axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let requiredKind := (required.find? (fun requirement ↦ requirement.1 == name)).map Prod.snd
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf (fullEnv.find? name).get!)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson requiredKind.isSome),
        ("required_kind", toJson requiredKind),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ACTUAL_SHIFT_DERIVATIVE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ACTUAL_SHIFT_DERIVATIVE_ORIGIN {summary.compress}"
