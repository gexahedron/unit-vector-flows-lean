module

public import JainFirst.Pairwise.NativeCylindricalGraphSupport
public import JainFirst.Pairwise.NativeCylindricalGraphMaps
public import JainFirst.Pairwise.NativeCylindricalGraphChords
public import JainFirst.Pairwise.NativeCylindricalGraphStrips
public import JainFirst.Pairwise.NativeCylindricalGraphModuli
public import JainFirst.Pairwise.NativeCylindricalGraphWeights
public import JainFirst.Pairwise.NativeCylindricalGraphEnds
public import JainFirst.Pairwise.NativeCylindricalGraphIncoming
import all JainFirst.Pairwise.NativeCylindricalGraphSupport
import all JainFirst.Pairwise.NativeCylindricalGraphMaps
import all JainFirst.Pairwise.NativeCylindricalGraphChords
import all JainFirst.Pairwise.NativeCylindricalGraphStrips
import all JainFirst.Pairwise.NativeCylindricalGraphModuli
import all JainFirst.Pairwise.NativeCylindricalGraphWeights
import all JainFirst.Pairwise.NativeCylindricalGraphEnds
import all JainFirst.Pairwise.NativeCylindricalGraphIncoming
import Lean

/-! Exhaustive actual-origin/exported-head/standard-three-axiom audit of full original graph support, equation, native carrier and signed-class transport in the constructed cylinder. Every private/generated originating declaration is included. This packet does not select regular perturbations or construct the full noncompact analytic branes. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalGraphSupport, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.remainingStage,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactSupport,
      `JainFirst.Pairwise.NativeCylindricalGraph.coordinates_mem_compactSupport,
      `JainFirst.Pairwise.NativeCylindricalGraph.image_coordinates_support,
      `JainFirst.Pairwise.NativeCylindricalGraph.image_assemble_support,
      `JainFirst.Pairwise.NativeCylindricalGraph.assemble_selected_false,
      `JainFirst.Pairwise.NativeCylindricalGraph.assemble_selected_true,
      `JainFirst.Pairwise.NativeCylindricalGraph.assemble_remaining,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactSupport_stage,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactSupport_stage_insert,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactSupport_outgoing,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoing_compactUpper,
      `JainFirst.Pairwise.NativeCylindricalGraph.torus_compactUpper,
      `JainFirst.Pairwise.NativeCylindricalGraph.antidiagonal_compactUpper,
      `JainFirst.Pairwise.NativeCylindricalGraph.originalUpper,
      `JainFirst.Pairwise.NativeCylindricalGraph.selected_compactUpper,
      `JainFirst.Pairwise.NativeCylindricalGraph.originalUpper_eq_brane_support]),
    (`JainFirst.Pairwise.NativeCylindricalGraphMaps, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.assembleC,
      `JainFirst.Pairwise.NativeCylindricalGraph.coordinatesC,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap_compactMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactMap_fullMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap_smooth,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactMap_smooth,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap_derivative,
      `JainFirst.Pairwise.NativeCylindricalGraph.assemble_area,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap_timeDerivative,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap_density,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap_residual,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullMap_equation_iff]),
    (`JainFirst.Pairwise.NativeCylindricalGraphChords, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.fullChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullChord_val,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactChord_val,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullChord_compactChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactChord_fullChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.chordEquiv]),
    (`JainFirst.Pairwise.NativeCylindricalGraphStrips, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.fullStrip,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactStrip,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullStrip_compactStrip,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactStrip_fullStrip,
      `JainFirst.Pairwise.NativeCylindricalGraph.stripEquiv,
      `JainFirst.Pairwise.NativeCylindricalGraph.stripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullStrip_energy,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullStrip_nonstationary_iff,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullStrip_translation_iff]),
    (`JainFirst.Pairwise.NativeCylindricalGraphModuli, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.movingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.movingStrip_translation_iff,
      `JainFirst.Pairwise.NativeCylindricalGraph.moduliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.moduliHomeomorph_mk,
      `JainFirst.Pairwise.NativeCylindricalGraph.moduliHomeomorph_isolated_iff,
      `JainFirst.Pairwise.NativeCylindricalGraph.isolatedStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.finite_isolatedStrip_iff,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullStrip_isOpen_singleton_iff,
      `JainFirst.Pairwise.NativeCylindricalGraph.moduliHomeomorph_energy]),
    (`JainFirst.Pairwise.NativeCylindricalGraphWeights, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.assemble_labels,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullClassMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.compactEvaluation,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullStrip_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalGraph.moduliHomeomorph_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalGraph.moduliHomeomorph_weight,
      `JainFirst.Pairwise.NativeCylindricalGraph.isolated_weighted_count,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullWeightedCount_eq]),
    (`JainFirst.Pairwise.NativeCylindricalGraphEnds, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.upperChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperChordEquiv_val,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperStripHomeomorph_map,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperStripHomeomorph_nonstationary_iff,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperModuliHomeomorph_mk,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperIsolatedHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingCompactChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphIsolatedHomeomorph]),
    (`JainFirst.Pairwise.NativeCylindricalGraphIncoming, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.incoming_compactUpper,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingCompactChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChord,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphIsolatedHomeomorph])]
  unless owners.size == 8 do
    throwError "Original graph cylindrical attachment audit must have exactly eight implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate original graph cylindrical attachment owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing original graph cylindrical attachment implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Original graph cylindrical attachment owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Original graph cylindrical attachment owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty original graph cylindrical attachment actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate original graph cylindrical attachment required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported original graph cylindrical attachment public head: {name}"
      if isPrivateName name then
        throwError m!"Original graph cylindrical attachment required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Original graph cylindrical attachment public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive original graph cylindrical attachment axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_GRAPH_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_GRAPH_ORIGIN {summary.compress}"
  unless seenRequired.size == 86 do
    throwError "Original graph cylindrical attachment audit must check exactly 86 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_GRAPH_SUMMARY {summary.compress}"
