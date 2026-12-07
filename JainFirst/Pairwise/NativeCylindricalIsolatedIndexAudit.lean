module

public import JainFirst.Floer.ConfinedMapEnergy
public import JainFirst.Pairwise.NativeCylindricalZeroGeometry
public import JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients
public import JainFirst.Pairwise.NativeCylindricalZeroRegularity
public import JainFirst.Pairwise.NativeCylindricalZeroEnergyReference
public import JainFirst.Pairwise.NativeCylindricalZeroEnergy
public import JainFirst.Pairwise.NativeCylindricalZeroRecovery
public import JainFirst.Pairwise.NativeCylindricalZeroSelected
public import JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice
public import JainFirst.Pairwise.NativeCylindricalIsolatedIndex
public import JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness
public import JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned
import all JainFirst.Floer.ConfinedMapEnergy
import all JainFirst.Pairwise.NativeCylindricalZeroGeometry
import all JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients
import all JainFirst.Pairwise.NativeCylindricalZeroRegularity
import all JainFirst.Pairwise.NativeCylindricalZeroEnergyReference
import all JainFirst.Pairwise.NativeCylindricalZeroEnergy
import all JainFirst.Pairwise.NativeCylindricalZeroRecovery
import all JainFirst.Pairwise.NativeCylindricalZeroSelected
import all JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice
import all JainFirst.Pairwise.NativeCylindricalIsolatedIndex
import all JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness
import all JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned
import Lean

/-!
# Exhaustive native cylindrical zero-recovery and isolated-index audit

The twelve implementation modules are inventoried by actual originating
module, including private helpers and generated declarations. Every one
of the 51 required public heads has its literal origin and declaration
kind checked. Every originating declaration is recursively audited for
axioms, admitting only the three standard logical axioms.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Floer.ConfinedMapEnergy,
    `JainFirst.Pairwise.NativeCylindricalZeroGeometry,
    `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients,
    `JainFirst.Pairwise.NativeCylindricalZeroRegularity,
    `JainFirst.Pairwise.NativeCylindricalZeroEnergyReference,
    `JainFirst.Pairwise.NativeCylindricalZeroEnergy,
    `JainFirst.Pairwise.NativeCylindricalZeroRecovery,
    `JainFirst.Pairwise.NativeCylindricalZeroSelected,
    `JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice,
    `JainFirst.Pairwise.NativeCylindricalIsolatedIndex,
    `JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness,
    `JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Floer.ConfinedMapEnergy.exists_stripDensity_bound_on_compact, `JainFirst.Floer.ConfinedMapEnergy, "theorem"),
    (`JainFirst.Floer.ConfinedMapEnergy.stripFiniteEnergy_of_longitudinal_memLp, `JainFirst.Floer.ConfinedMapEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.radius, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalZero.radius_pos, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.radius_le_spatial, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.radius_le_geometric, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.region, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalZero.region_open, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.zero_mem_region, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.region_subset, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.value_mem_radius, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.value_mem_geometric, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.background_smooth, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.ambientGeometry, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalZero.tube_eq, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.readout_eq_tube, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.physicalReadout, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalZero.full_ends, `JainFirst.Pairwise.NativeCylindricalZeroGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.valueFeature_eq, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.timedValue_eq, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.vertical_eq_tube, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.read_eq_tube, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.horizontal_eq_tube, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.principal_eq_pair, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.residual_eq_pair, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.coefficients, `JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.finite_boundaries, `JainFirst.Pairwise.NativeCylindricalZeroRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.zero_weak, `JainFirst.Pairwise.NativeCylindricalZeroRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.zero_regular, `JainFirst.Pairwise.NativeCylindricalZeroRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.full_boundaries, `JainFirst.Pairwise.NativeCylindricalZeroRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.ambient_longitudinal_memLp_of_translationJet, `JainFirst.Pairwise.NativeCylindricalZeroEnergyReference, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.map_longitudinal_memLp, `JainFirst.Pairwise.NativeCylindricalZeroEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.finiteEnergy_of_regular, `JainFirst.Pairwise.NativeCylindricalZeroEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.exists_nativeStrip_of_zero, `JainFirst.Pairwise.NativeCylindricalZeroRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.exists_open_native_recovery, `JainFirst.Pairwise.NativeCylindricalZeroRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.selectedLocalRecovery, `JainFirst.Pairwise.NativeCylindricalZeroSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.selected_index_one_of_isolated, `JainFirst.Pairwise.NativeCylindricalZeroSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalZero.selected_isolated_iff_index_one, `JainFirst.Pairwise.NativeCylindricalZeroSelected, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.exists_nativeForwardSlice_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.index_one_of_isolated_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedIndexSlice, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.SelectedLocalRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedIndex, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.selected_index_one_of_isolated_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.selected_isolated_iff_index_one_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.isolated_set_eq_indexOneQuotient_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.isolatedStrip_finite_of_indexOneQuotient_finite, `JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.isolatedStrip_finite_of_window_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedFiniteness, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.isolated_set_eq_indexOneQuotient, `JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.retainedData_outgoing_isolatedStrip_finite_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.retainedData_incoming_isolatedStrip_finite_of_localRecovery, `JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.retainedData_outgoing_isolatedStrip_finite, `JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalIsolated.retainedData_incoming_isolatedStrip_finite, `JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned, "theorem")]
  unless owners.size == 12 do
    throwError "Cylindrical isolated-index audit must include exactly twelve implementation owners"
  unless required.size == 51 do
    throwError "Cylindrical isolated-index audit must require exactly 51 public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 46 do
    throwError "Cylindrical isolated-index audit must require exactly 46 public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 5 do
    throwError "Cylindrical isolated-index audit must require exactly five public definitions"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical isolated-index implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical isolated-index implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical isolated-index owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical isolated-index owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Cylindrical isolated-index owner lacks required public heads: {owner}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate cylindrical isolated-index public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required cylindrical isolated-index head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported cylindrical isolated-index public head: {name}"
    if isPrivateName name then
      throwError m!"Required cylindrical isolated-index public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required cylindrical isolated-index head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required cylindrical isolated-index head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required cylindrical isolated-index head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required cylindrical isolated-index head has the wrong declaration kind: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Cylindrical isolated-index actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Cylindrical isolated-index actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical isolated-index axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf (fullEnv.find? name).get!)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_ISOLATED_INDEX_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CYLINDRICAL_ISOLATED_INDEX_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_ISOLATED_INDEX_TOTAL {summary.compress}"
