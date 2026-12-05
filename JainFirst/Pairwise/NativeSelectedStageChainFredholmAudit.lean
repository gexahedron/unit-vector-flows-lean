module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholmModels
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmReadout
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmConstruction
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmTelescoping
public import JainFirst.Pairwise.NativeSelectedStageChainFredholm
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmConcentration
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmRecovered
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmModels
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmReadout
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmConstruction
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmTelescoping
import all JainFirst.Pairwise.NativeSelectedStageChainFredholm
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmConcentration
import all JainFirst.Pairwise.NativeSelectedStageChainFredholmRecovered
import Lean

/-!
Exhaustive actual-origin and exported-head audit of native cross-ended retained
Fredholm construction. Every private, generated and structure declaration owned
by the implementation roots is checked recursively. Only the three standard
Lean axioms are permitted. Final strict receipts bind actual sources, direct
imports, configuration, logs and all five compiler artifacts.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.dimension,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmModels, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.exists_chordModels,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmModels, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.ChordReading.plane,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.ChordReading.transverse,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.ChordReading.exists_factor,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.ChordReading.exists_unitary_comparison,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.ChordReading.map_plane_of_comparison,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.exists_chordAngles,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.exists_chordUnitaryNormalization,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.exists_compactAxialGauge,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.axialBoundaryFrames,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.continuous_axialBoundaryFrames,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.axialBoundaryFrames_plane,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.complexBoundaryAngle_axial,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.BoundaryReadout.angle,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmReadout, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.exists_retainedReadouts,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmConstruction, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.indexAngle_defect_of_matched_endCorrections,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmTelescoping, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.chordCorrection,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmTelescoping, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.prescribedIndexAngle_eq_correction,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmTelescoping, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.selectedSection_index_sub_sum_eq_maslov,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholm, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.chart_index_sub_sum_eq_maslov,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholm, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.energy_sub_sum_eq_pi_mul_selectedSection_index_defect,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholm, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.ordinaryStage_indexTwo_selected_profiles_critical,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmConcentration, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.ordinaryStage_indexTwo_sequence_selected_profiles_critical,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmConcentration, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.eventually_retainedFrames_nativeStrip_index_add,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmRecovered, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.eventually_retainedFrames_nativeStrip_index_two,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmRecovered, true),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.retainedCorrection_nativeStrip,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmRecovered, false),
    (`JainFirst.Pairwise.NativeSelectedStageChainFredholm.eventually_originalRetainedCorrection_index_two,
      `JainFirst.Pairwise.NativeSelectedStageChainFredholmRecovered, true)]
  unless required.size == 28 do
    throwError "Native chain Fredholm audit must check exactly 28 public heads"
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmModels,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmAngles,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmReadout,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmConstruction,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmTelescoping,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholm,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmConcentration,
    `JainFirst.Pairwise.NativeSelectedStageChainFredholmRecovered]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native chain Fredholm implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native chain Fredholm owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native chain Fredholm owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Native chain Fredholm actual-origin inventory is empty: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, isTheorem) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate native chain Fredholm public head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native chain Fredholm public head: {name}"
      if isPrivateName name then
        throwError m!"Required native chain Fredholm head is private: {name}"
      unless names.contains name do
        throwError m!"Required native chain Fredholm head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
        unless isTheorem do throwError m!"Required native chain Fredholm definition is a theorem: {name}"
      | some (.defnInfo _) =>
        if isTheorem then throwError m!"Required native chain Fredholm theorem is a definition: {name}"
      | _ => throwError m!"Unexpected native chain Fredholm declaration kind: {name}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native chain Fredholm axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun row ↦ row.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CHAIN_FREDHOLM_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson ownerRequired.size),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_CHAIN_FREDHOLM_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Native chain Fredholm required-head inventory has an unrecognized owner"
