module

public import JainFirst.Pairwise.NativeCylindricalGraphEndClasses
public import JainFirst.Pairwise.NativeCylindricalGraphEndCounts
import all JainFirst.Pairwise.NativeCylindricalGraphEndClasses
import all JainFirst.Pairwise.NativeCylindricalGraphEndCounts
import Lean

/-! Exhaustive actual-origin, exported-head, and recursive standard-three-axiom audit
of the actual full-dart cylindrical end class and weighted-count naturality.
Every private/generated declaration of both implementation origins is included.
No isolated-strip finiteness or independent normalization is inferred. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalGraphEndClasses, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.fullEndInclusion,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullEndInclusion_apply,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullEndInclusion_labels,
      `JainFirst.Pairwise.NativeCylindricalGraph.fullEndClassMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingEndClassMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingEndClassMap,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphStrip_map,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphStrip_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphStrip_map,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphStrip_polygonClass]),
    (`JainFirst.Pairwise.NativeCylindricalGraphEndCounts, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.compactStrip_nonstationary,
      `JainFirst.Pairwise.NativeCylindricalGraph.moduliHomeomorph_symm_mk,
      `JainFirst.Pairwise.NativeCylindricalGraph.upperIsolatedHomeomorph_val,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphModuli_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphIsolatedHomeomorph_val,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingFullEndEvaluation,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphModuli_weight,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingFullEnd_weighted_count,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingFullEndWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingFullEndWeightedCount_eq,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphModuli_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphIsolatedHomeomorph_val,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingFullEndEvaluation,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphModuli_weight,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingFullEnd_weighted_count,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingFullEndWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingFullEndWeightedCount_eq])]
  unless owners.size == 2 do
    throwError "Cylindrical original end class/count audit must have exactly two implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical original end class/count owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical original end class/count implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical original end class/count owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical original end class/count owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty cylindrical original end class/count actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate cylindrical original end class/count required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical original end class/count public head: {name}"
      if isPrivateName name then
        throwError m!"Cylindrical original end class/count required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Cylindrical original end class/count public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical original end class/count axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_ORIGINAL_END_COUNT_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_ORIGINAL_END_COUNT_ORIGIN {summary.compress}"
  unless seenRequired.size == 27 do
    throwError "Cylindrical original end class/count audit must check exactly 27 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_ORIGINAL_END_COUNT_SUMMARY {summary.compress}"
