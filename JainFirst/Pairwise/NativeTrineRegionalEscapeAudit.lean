module

public import JainFirst.Pairwise.NativeTrineRegionalSeparation
import all JainFirst.Pairwise.NativeTrineRegionalSeparation
public import JainFirst.Pairwise.NativeTrineRegionalEscape
import all JainFirst.Pairwise.NativeTrineRegionalEscape
public import JainFirst.Pairwise.NativeTrineRegionalEscapeFinite
import all JainFirst.Pairwise.NativeTrineRegionalEscapeFinite
public import JainFirst.Pairwise.NativeTrineRegionalEscapeSelected
import all JainFirst.Pairwise.NativeTrineRegionalEscapeSelected
import Lean

/-! Exhaustive actual-origin and exported-API audit for the regional
local-trine compact-escape package. All declarations originating in the
four implementation modules, including private and generated declarations,
must use only the standard three recursive axioms. The thirteen required
public theorem heads have exact owners and kernel kinds checked.
This audit grants no compiler acceptance until it is actually executed. -/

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
    (`JainFirst.Pairwise.NativeTrineRegionalSeparation, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_right_separation, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_two_separations, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalEscape, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_shift_separation, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_open_eventually_regionalZero_recovery_avoids, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_recovery_outside_compact, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_nativeStrip_outside_compact, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendsto_cocompact_regionalZero_recovery, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.not_tendsto_regionalZero_recovery_unbroken, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalEscapeFinite, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.eventually_recovery_outside_compacts, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.exists_neck_quotient_outside_compacts, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.exists_neck_recoveredStrip_outside_compacts, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalEscapeSelected, #[
      (`JainFirst.Pairwise.TrineAmbient.originalLocalPacket_regionalFamily_exists_neck_quotient_outside_compacts, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.originalLocalPacket_regionalFamily_exists_neck_recoveredStrip_outside_compacts, "theorem")])
]

  unless expected.size == 4 do
    throwError "Regional trine escape audit must check four implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 13 do
    throwError "Regional trine escape audit must check thirteen required public heads"
  unless expected.all (fun entry ↦ entry.2.all (fun requirement ↦ requirement.2 == "theorem")) do
    throwError "Every required regional trine escape public head must be a theorem"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate regional trine escape implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Regional trine escape owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing regional trine escape implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Regional trine escape owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Regional trine escape owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Regional trine escape actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required regional trine escape declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate regional trine escape public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported regional trine escape public head: {name}"
      if isPrivateName name then
        throwError m!"Required regional trine escape head is private: {name}"
      unless names.contains name do
        throwError m!"Required regional trine escape head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required regional trine escape head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong regional trine escape declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive regional trine escape axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_TRINE_ESCAPE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_TRINE_ESCAPE_ORIGIN {summary.compress}"
