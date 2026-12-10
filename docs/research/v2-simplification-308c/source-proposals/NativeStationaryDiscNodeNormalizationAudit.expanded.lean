module

public import JainFirst.Pairwise.NativeStationaryDiscNodeNormalization
import all JainFirst.Pairwise.NativeStationaryDiscNodeNormalization
import Lean

/-!
Exhaustive origin-module and recursive-axiom audit of stationary node
normalization. It checks the actual compact-square preglue, native strip
quotient, original polygon class and coefficients, retained critical disc,
and the rooted two-component building with the same marked representative.
No gluing or Sobolev norm statement is among these conclusions.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization
  let required : Array Name := #[
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.stationaryPreglue_translate_to_node_zero,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.stationaryPreglue_closeness_to_node_zero,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.translatedStrip_same_point,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.translatedStrip_same_class,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.nativeStrip_node_normalization_weight,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.trineStrip_node_normalization_weight,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.trineCriticalPreglue_normalize_node,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.stationaryFace_normalizeNode_reparametrizes,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.stationaryFace_normalizeNode_same_building,
    `JainFirst.Pairwise.NativeStationaryDiscNodeNormalization.stationaryFace_normalizeNode_same_disc_component]
  unless required.size == 10 do
    throwError "Stationary-node audit must check ten required public theorems"
  unless fullEnv.header.moduleNames.contains owner do
    throwError m!"Stationary-node audit did not import {owner}"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Stationary-node owner needs direct public and import-all imports"
  let names := fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
  unless names.size >= required.size do
    throwError "Stationary-node audit found fewer declarations than required theorem heads"
  let mut seenRequired : Array Name := #[]
  for name in required do
    if seenRequired.contains name then
      throwError m!"Duplicate required stationary-node head: {name}"
    seenRequired := seenRequired.push name
    unless fullEnv.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing, private or non-exported stationary-node head: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Stationary-node head has no owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Stationary-node head has wrong owner: {name}"
    match fullEnv.find? name with
    | some (.thmInfo info) => logInfo m!"Stationary-node public theorem {name}: {info.type}"
    | _ => throwError m!"Stationary-node head is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Stationary-node audit passed for all {names.size} declarations in its owned module; all {required.size} required public theorems have the original owner."
