module

public import JainFirst.Unconditional.DiscAlignedPreglue.Geometry
public import JainFirst.Unconditional.DiscAlignedPreglue.Residual
public import JainFirst.Unconditional.DiscAlignedPreglue.Class
public import JainFirst.Unconditional.DiscAlignedPreglue.Index
public import JainFirst.Unconditional.DiscAlignedPreglue.UniformIndex
public import JainFirst.Unconditional.DiscAlignedPreglue.Selection
public import JainFirst.Unconditional.DiscAlignedPreglue.NodeBounds
public import JainFirst.Unconditional.DiscAlignedPreglue.UniformNodal
import all JainFirst.Unconditional.DiscAlignedPreglue.Geometry
import all JainFirst.Unconditional.DiscAlignedPreglue.Residual
import all JainFirst.Unconditional.DiscAlignedPreglue.Class
import all JainFirst.Unconditional.DiscAlignedPreglue.Index
import all JainFirst.Unconditional.DiscAlignedPreglue.UniformIndex
import all JainFirst.Unconditional.DiscAlignedPreglue.Selection
import all JainFirst.Unconditional.DiscAlignedPreglue.NodeBounds
import all JainFirst.Unconditional.DiscAlignedPreglue.UniformNodal
import Lean

/-! Exhaustive actual-origin, public-head, declaration-kind and recursive standard-three-axiom audit of the aligned physical disc-preglue construction and uniform nodal-point estimates. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Unconditional.DiscAlignedPreglue.Geometry, #[
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_disc,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_mark,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_mark_eq_one,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_quotient,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_class,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_maslov,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_holomorphic,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_frozenHolomorphic,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_stripMap,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_smooth,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_atOutput,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_atInput,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_atLower,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_atUpper,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_eq_chord_of_far,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_reverseFlow,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_rescaled_core,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_rescaled_core_section,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue_tendstoUniformlyOn,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc_ordinaryPhysicalHolomorphic]),
    (`JainFirst.Unconditional.DiscAlignedPreglue.Residual, #[
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_alignedResidualControl,
      `JainFirst.Unconditional.DiscAlignedPreglue.ordinaryAlignedMember,
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_common_ordinary_alignedResidualControl]),
    (`JainFirst.Unconditional.DiscAlignedPreglue.Class, #[
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_ordinaryAlignedLowerSmoothing_class_nhd_uniform,
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_ordinaryAlignedUpperSmoothing_class_nhd_uniform]),
    (`JainFirst.Unconditional.DiscAlignedPreglue.Index, #[
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_ordinaryAlignedSmoothing_index_nhd_uniform]),
    (`JainFirst.Unconditional.DiscAlignedPreglue.UniformIndex, #[
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_common_ordinaryAlignedSmoothing_index_nhd]),
    (`JainFirst.Unconditional.DiscAlignedPreglue.Selection, #[
      `JainFirst.Unconditional.DiscAlignedPreglue.selectedChart,
      `JainFirst.Unconditional.DiscAlignedPreglue.selectedPreglue,
      `JainFirst.Unconditional.DiscAlignedPreglue.selectedPreglue_eq,
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_selectedResidualControl,
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_selectedNodalInverse]),
    (`JainFirst.Unconditional.DiscAlignedPreglue.NodeBounds, #[
      `JainFirst.Unconditional.DiscRightInverse.exists_frameInverse_uniform_bound,
      `JainFirst.Unconditional.DiscRightInverse.exists_nodeEvaluation_uniform_bound,
      `JainFirst.Unconditional.DiscRightInverse.exists_faceNodeEvaluation_uniform_bound]),
    (`JainFirst.Unconditional.DiscAlignedPreglue.UniformNodal, #[
      `JainFirst.Unconditional.DiscRightInverse.exists_uniform_nodalInverseData,
      `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_nodalFaceInverse_uniform_node,
      `JainFirst.Unconditional.DiscAlignedPreglue.exists_selectedNodalInverse_uniform_node])]
  unless owners.size == 8 do
    throwError "Aligned disc audit must check all eight implementation origins"
  let requiredDefinitions : Array Name := #[
    `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.attachedDisc,
    `JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.alignedPreglue,
    `JainFirst.Unconditional.DiscAlignedPreglue.ordinaryAlignedMember,
    `JainFirst.Unconditional.DiscAlignedPreglue.selectedChart,
    `JainFirst.Unconditional.DiscAlignedPreglue.selectedPreglue]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate aligned disc owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing aligned disc implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Aligned disc owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Aligned disc owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty aligned disc actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate aligned disc required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported aligned disc public head: {name}"
      if isPrivateName name then
        throwError m!"Aligned disc required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Aligned disc public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.defnInfo _) =>
        unless requiredDefinitions.contains name do
          throwError m!"Required theorem was replaced by a definition: {name}"
      | some (.thmInfo _) =>
        if requiredDefinitions.contains name then
          throwError m!"Required definition was replaced by a theorem: {name}"
      | _ => throwError m!"Unexpected declaration kind for required public head: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive aligned disc axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ALIGNED_DISC_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ALIGNED_DISC_ORIGIN {summary.compress}"
  unless seenRequired.size == 40 do
    throwError "Aligned disc audit must check exactly 40 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ALIGNED_DISC_SUMMARY {summary.compress}"
