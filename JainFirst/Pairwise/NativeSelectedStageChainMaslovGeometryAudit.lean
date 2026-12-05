module

public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryAngles
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryNative
import all JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections
import all JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts
import all JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryAngles
import all JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
import all JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames
import all JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary
import all JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryNative
import Lean

/-!
Exhaustive actual-origin and exported-head audit of the actual chain Thom
sections, closed winding evaluation and native physical-frame specialization.
Every private/generated declaration is checked recursively. Only the three
standard axioms are allowed; strict external receipts bind source and all
five compiler artifacts to the same direct imports and configuration.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.scalarBridge,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.scalarCompletion,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.completedSquareSection,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.completedSquareSection_nonzero,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.completedSquarePairMap,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.completedSquarePairMap_proj,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.completedSquarePairMap_bottom,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.completedSquarePairMap_top,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.completedSquarePairMap_end_eq,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.horizontalLabelledSection,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.labelledSquareLift,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.labelledSquareLift_proj,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.labelledSquareLift_bottom,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.labelledSquareLift_top,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.labelledSquareLift_end_eq,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.framedSquareChain_windingDefect_eq_horizontalAngleDefect,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryAngles, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.boundaryAngle,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.framedSquareHorizontalAngle_eq_boundaryAngle_of_dense_planes,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.closedLabelledThomWinding_signedSquare_chain_eq_boundaryAngles,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeCoordinates,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeCoordinates_complex,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeGauge,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeGauge_continuous,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeFrame,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeFrame_continuous,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeFrame_apply,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeFrame_end_eq,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.boundaryAngle_conjugate,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.boundaryAngle_constReference,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeBoundary,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeBoundary_continuous,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeBoundary_angle,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeBoundary_plane,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.stageClosedDifference_eq_signedSquare,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryNative, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry.nativeClosedMaslov_eq_readoutAngle,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryNative, true)]
  unless required.size == 35 do
    throwError "Native chain geometry geometry audit required-head count changed"
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections,
    `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryLifts,
    `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryAngles,
    `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry,
    `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames,
    `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary,
    `JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryNative]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native chain geometry implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native chain geometry owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native chain geometry owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Native chain geometry actual-origin inventory is empty: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, isTheorem) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate native chain geometry public head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native chain geometry public head: {name}"
      if isPrivateName name then
        throwError m!"Required native chain geometry head is private: {name}"
      unless names.contains name do
        throwError m!"Required native chain geometry head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
        unless isTheorem do throwError m!"Required native chain geometry definition is a theorem: {name}"
      | some (.defnInfo _) =>
        if isTheorem then throwError m!"Required native chain geometry theorem is a definition: {name}"
      | _ => throwError m!"Unexpected native chain geometry declaration kind: {name}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native chain geometry axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun row ↦ row.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CHAIN_GEOMETRY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson ownerRequired.size),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_CHAIN_GEOMETRY_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Native chain geometry required-head inventory has an unrecognized owner"
