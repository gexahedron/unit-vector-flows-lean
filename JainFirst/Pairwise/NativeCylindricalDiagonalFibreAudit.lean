module

public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreMaps
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreModuli
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreActual
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreWeights
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreCounts
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreMaps
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreModuli
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreActual
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreWeights
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreCounts
import Lean

/-!
# Exhaustive audit of native cylindrical end-fibre transport

All 77 named exported declarations are read out explicitly and checked in
Lean's exporting environment against their actual source-module owners.
Every declaration emitted by the six source modules, including private and
generated declarations, is audited recursively. Only Lean's standard three
logical axioms are permitted; machine-readable rows and aggregate totals
record the exact checked scope.
-/

#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactProjection
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactInsertion
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.contMDiff_compactProjection
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.contMDiff_compactInsertion
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactProjection_derivative
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactInsertion_derivative
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap_insertMap
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_projectMap
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap_smooth
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_smooth
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap_derivative
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_derivative
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.ambientForm
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactForm
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_timeDerivative
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_density
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_residual
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_equation_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper_outgoing
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper_torus
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper_antidiagonal
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertChord
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertChord_val
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectChord
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectChord_val
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectChord_insertChord
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertChord_projectChord
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.chordFibreEquiv
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectStrip
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectStrip_insertStrip
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_projectStrip
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.stripFibreEquiv
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_energy
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectStrip_energy
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_nonstationary_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.stripEquiv
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.stripHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.movingStripHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_translation_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.movingStrip_translation_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_mk
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_isolated_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.isolatedStripHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.finite_isolatedStrip_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_chord_point
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingChordEquiv
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_all_constant
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingStripHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingModuliHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingIsolatedStripHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_finite_isolated_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incoming_all_constant
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingStripHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingModuliHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingIsolatedStripHomeomorph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incoming_finite_isolated_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.fibreInclusion
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.fibreInclusion_labels
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.fibreClassMap
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.restrictedEvaluation
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.restrictedEvaluation_absolute
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.restrictedEvaluation_disc
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_polygonClass
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_polygonClass
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_weight
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.isolated_weighted_count
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_weighted_count
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingWeightedCount
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingWeightedCount_eq
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incoming_weighted_diagonal_count
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingDiagonalWeightedCount
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingDiagonalWeightedCount_eq

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalDiagonalFibreMaps, #[
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactProjection,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactInsertion,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.contMDiff_compactProjection,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.contMDiff_compactInsertion,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactProjection_derivative,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactInsertion_derivative,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap_insertMap,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_projectMap,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap_smooth,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_smooth,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectMap_derivative,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_derivative,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.ambientForm,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactForm,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_timeDerivative,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_density,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_residual,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertMap_equation_iff]),
    (`JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips, #[
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper_outgoing,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper_torus,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.compactUpper_antidiagonal,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertChord,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertChord_val,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectChord,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectChord_val,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectChord_insertChord,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertChord_projectChord,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.chordFibreEquiv,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectStrip,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectStrip_insertStrip,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_projectStrip,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.stripFibreEquiv,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_energy,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.projectStrip_energy,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_nonstationary_iff,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.stripEquiv]),
    (`JainFirst.Pairwise.NativeCylindricalDiagonalFibreModuli, #[
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.stripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.movingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_translation_iff,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.movingStrip_translation_iff,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_mk,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_isolated_iff,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.isolatedStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.finite_isolatedStrip_iff]),
    (`JainFirst.Pairwise.NativeCylindricalDiagonalFibreActual, #[
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_chord_point,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_all_constant,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingIsolatedStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_finite_isolated_iff,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incoming_all_constant,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingIsolatedStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incoming_finite_isolated_iff]),
    (`JainFirst.Pairwise.NativeCylindricalDiagonalFibreWeights, #[
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.fibreInclusion,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.fibreInclusion_labels,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.fibreClassMap,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.restrictedEvaluation,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.restrictedEvaluation_absolute,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.restrictedEvaluation_disc,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.insertStrip_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.moduliHomeomorph_weight,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.isolated_weighted_count]),
    (`JainFirst.Pairwise.NativeCylindricalDiagonalFibreCounts, #[
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoing_weighted_count,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.outgoingWeightedCount_eq,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incoming_weighted_diagonal_count,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingDiagonalWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre.incomingDiagonalWeightedCount_eq])]
  unless owners.size == 6 do
    throwError "Cylindrical fibre audit must have exactly six implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical fibre owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical fibre implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical fibre owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical fibre owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty cylindrical fibre actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate cylindrical fibre required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical fibre public head: {name}"
      if isPrivateName name then
        throwError m!"Cylindrical fibre required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Cylindrical fibre public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical fibre axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_FIBRE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_FIBRE_ORIGIN {summary.compress}"
  unless seenRequired.size == 77 do
    throwError "Cylindrical fibre audit must check exactly 77 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_FIBRE_SUMMARY {summary.compress}"
