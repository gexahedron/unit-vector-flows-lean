module

public import JainFirst.Pairwise.NativeRestoredTrineEnergyBasics
import all JainFirst.Pairwise.NativeRestoredTrineEnergyBasics
public import JainFirst.Pairwise.NativeRestoredTrineExteriorEnergy
import all JainFirst.Pairwise.NativeRestoredTrineExteriorEnergy
public import JainFirst.Pairwise.NativeRestoredTrineEnergy
import all JainFirst.Pairwise.NativeRestoredTrineEnergy
import Lean

/-! Exhaustive actual-origin/private/generated/public-API and recursive Std3 audit
for original retained restored-offset correction physical energy. Exact source,
strict receipt, artifact and fresh stdout bindings are checked externally. -/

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
    (`JainFirst.Pairwise.NativeRestoredTrineEnergyBasics, #[
      (`JainFirst.Pairwise.NativeRestoredEnergy.completed_open_value_and_velocity_memLp_two, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredEnergy.trine_native_longitudinal_memLp_two, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredEnergy.memLp_longitudinal_of_exterior_comparison, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredTrineExteriorEnergy, #[
      (`JainFirst.Pairwise.NativeRestoredEnergy.component_shifted_ambient_longitudinal_memLp_two, "theorem")]),
    (`JainFirst.Pairwise.NativeRestoredTrineEnergy, #[
      (`JainFirst.Pairwise.NativeRestoredEnergy.correction_finiteEnergy, "theorem")])]
  unless expected.size == 3 do
    throwError "Restored energy audit must check exactly three implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 5 do
    throwError "Restored energy audit must check exactly five public theorem heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate restored energy implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Restored energy owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing restored energy implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Restored energy owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Restored energy owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Restored energy actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless expectedKind == "theorem" do
        throwError m!"Unsupported required restored energy declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate restored energy public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported restored energy public head: {name}"
      if isPrivateName name then
        throwError m!"Required restored energy head is private: {name}"
      unless names.contains name do
        throwError m!"Required restored energy head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required restored energy head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong restored energy declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive restored energy axiom in {name}: {axiomName}"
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
      logInfo m!"RESTORED_ENERGY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RESTORED_ENERGY_ORIGIN {summary.compress}"
