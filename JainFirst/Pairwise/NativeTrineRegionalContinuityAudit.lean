module

public import JainFirst.Pairwise.NativeTrineRegionalContinuityTube
import all JainFirst.Pairwise.NativeTrineRegionalContinuityTube
public import JainFirst.Pairwise.NativeTrineRegionalContinuity
import all JainFirst.Pairwise.NativeTrineRegionalContinuity
public import JainFirst.Pairwise.NativeTrineRegionalContinuityFamily
import all JainFirst.Pairwise.NativeTrineRegionalContinuityFamily
public import JainFirst.Pairwise.NativeTrineRegionalContinuityLocal
import all JainFirst.Pairwise.NativeTrineRegionalContinuityLocal
public import JainFirst.Pairwise.NativeTrineCoherentEscape
import all JainFirst.Pairwise.NativeTrineCoherentEscape
public import JainFirst.Pairwise.NativeTrineCoherentContinuity
import all JainFirst.Pairwise.NativeTrineCoherentContinuity
import Lean

/-! Exhaustive actual-origin and exported-API audit for original-regional-zero
full-square continuity and its same-coherent-family geometric attachments.
Every declaration originating in the six implementation
modules, including private and generated declarations, must use only the standard
three recursive axioms. The twenty-four required public heads (twenty theorems and
four definitions) have exact owners and kernel kinds checked.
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
    (`JainFirst.Pairwise.NativeTrineRegionalContinuityTube, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuousOn_splicedCompactTube, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalContinuity, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_compactValues, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_nativeStrip_map, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalContinuityFamily, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalRayInclusion, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalRayInclusion, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalSourceNeighborhood, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.isOpen_regionalSourceNeighborhood, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.mem_regionalSourceNeighborhood, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalSourceParameter, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalSourceParameter, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.regionalSourceCoordinates, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_nativeStrip_map_on_ray, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_recovery_map_on_ray, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_recovery_on_ray, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_quotient_on_ray, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalContinuityLocal, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray_of_local_coordinates, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentEscape, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nonstationaryNeck_of_originalLocalPacket, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_neck_quotient_outside_compacts_of_originalLocalPacket, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentContinuity, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_regionalSourceCoordinates, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_physicalMap, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_recoveredStrip, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_quotient, "theorem")])
]

  unless expected.size == 6 do
    throwError "Regional trine continuity audit must check six implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 24 do
    throwError "Regional trine continuity audit must check twenty-four required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦
      count + (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 20 do
    throwError "Regional trine continuity audit must check twenty public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦
      count + (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 4 do
    throwError "Regional trine continuity audit must check four public definitions"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate regional trine continuity implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Regional trine continuity owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing regional trine continuity implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Regional trine continuity owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Regional trine continuity owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Regional trine continuity actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required regional trine continuity declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate regional trine continuity public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported regional trine continuity public head: {name}"
      if isPrivateName name then
        throwError m!"Required regional trine continuity head is private: {name}"
      unless names.contains name do
        throwError m!"Required regional trine continuity head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required regional trine continuity head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong regional trine continuity declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive regional trine continuity axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_TRINE_CONTINUITY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_TRINE_CONTINUITY_ORIGIN {summary.compress}"
