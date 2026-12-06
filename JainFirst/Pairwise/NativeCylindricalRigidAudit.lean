module

public import JainFirst.Pairwise.NativeCylindricalRigidConcentration
public import JainFirst.Pairwise.NativeCylindricalRigidProfiles
public import JainFirst.Pairwise.NativeCylindricalRigidProfilesLiteral
public import JainFirst.Pairwise.NativeCylindricalRigidNecks
public import JainFirst.Pairwise.NativeCylindricalRigidConvergence
public import JainFirst.Pairwise.NativeCylindricalRigidIsolation
public import JainFirst.Pairwise.NativeCylindricalRigidFiniteness
public import JainFirst.Pairwise.NativeCylindricalRigidFinitenessLiteral
public import JainFirst.Pairwise.NativeCylindricalRigidAligned
import all JainFirst.Pairwise.NativeCylindricalRigidConcentration
import all JainFirst.Pairwise.NativeCylindricalRigidProfiles
import all JainFirst.Pairwise.NativeCylindricalRigidProfilesLiteral
import all JainFirst.Pairwise.NativeCylindricalRigidNecks
import all JainFirst.Pairwise.NativeCylindricalRigidConvergence
import all JainFirst.Pairwise.NativeCylindricalRigidIsolation
import all JainFirst.Pairwise.NativeCylindricalRigidFiniteness
import all JainFirst.Pairwise.NativeCylindricalRigidFinitenessLiteral
import all JainFirst.Pairwise.NativeCylindricalRigidAligned
import Lean

/-! Exhaustive actual-origin, exported-kind and recursive standard-axiom
checking for the original cylindrical index-one no-concentration,
single-profile compactness, whole-strip quotient convergence, isolation
and complete quotient finiteness. Every private/generated declaration
from all nine implementation origins is inspected. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalRigidConcentration, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.energy_eq_first_of_constant_index,
      `JainFirst.Pairwise.NativeCylindricalRigid.exists_retained_chain_bubble_budget_of_constant_index,
      `JainFirst.Pairwise.NativeCylindricalRigid.chainIndex_nonneg_of_regular,
      `JainFirst.Pairwise.NativeCylindricalRigid.chainIndex_le_source_sub_two_of_bubble_budget,
      `JainFirst.Pairwise.NativeCylindricalRigid.not_concentrates_of_constant_index_lt_two,
      `JainFirst.Pairwise.NativeCylindricalRigid.not_concentrates_of_constant_index_lt_two_of_window,
      `JainFirst.Pairwise.NativeCylindricalRigid.not_concentrates_shifted_index_one]),
    (`JainFirst.Pairwise.NativeCylindricalRigidProfiles, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.selected_concentration_eq_empty,
      `JainFirst.Pairwise.NativeCylindricalRigid.selected_nonstationary_of_concentration_empty,
      `JainFirst.Pairwise.NativeCylindricalRigid.retainedChain_energy_le_of_uniform_bound,
      `JainFirst.Pairwise.NativeCylindricalRigid.chainIndex_le_source_of_energy_le,
      `JainFirst.Pairwise.NativeCylindricalRigid.chain_length_eq_zero_of_index_one,
      `JainFirst.Pairwise.NativeCylindricalRigid.exists_single_selected_profile_index_one_of_window]),
    (`JainFirst.Pairwise.NativeCylindricalRigidProfilesLiteral, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.not_concentrates_index_one_literal_of_window,
      `JainFirst.Pairwise.NativeCylindricalRigid.exists_single_selected_profile_index_one_literal_of_window]),
    (`JainFirst.Pairwise.NativeCylindricalRigidNecks, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.confined_compact_slice_width,
      `JainFirst.Pairwise.NativeCylindricalRigid.confined_exterior_neck_close]),
    (`JainFirst.Pairwise.NativeCylindricalRigidConvergence, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.singleProfile_tendsto_map,
      `JainFirst.Pairwise.NativeCylindricalRigid.singleProfile_tendsto_quotient]),
    (`JainFirst.Pairwise.NativeCylindricalRigidIsolation, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.selected_endReadoutJets,
      `JainFirst.Pairwise.NativeCylindricalRigid.selected_indexOne_isolated,
      `JainFirst.Pairwise.NativeCylindricalRigid.allStripsRegular_indexOne_isolated]),
    (`JainFirst.Pairwise.NativeCylindricalRigidFiniteness, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.indexOneQuotient,
      `JainFirst.Pairwise.NativeCylindricalRigid.indexOne_subsequence_eventually_eq_of_window,
      `JainFirst.Pairwise.NativeCylindricalRigid.indexOneQuotient_finite_of_window]),
    (`JainFirst.Pairwise.NativeCylindricalRigidFinitenessLiteral, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.indexOneQuotient_finite_literal_of_window]),
    (`JainFirst.Pairwise.NativeCylindricalRigidAligned, #[
      `JainFirst.Pairwise.NativeCylindricalRigid.retainedData_outgoing_indexOneQuotient_finite,
      `JainFirst.Pairwise.NativeCylindricalRigid.retainedData_incoming_indexOneQuotient_finite])]
  unless owners.size == 9 do
    throwError "Cylindrical rigid audit must have exactly nine implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical rigid owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical rigid implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical rigid owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical rigid owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty cylindrical rigid actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate cylindrical rigid required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical rigid public head: {name}"
      if isPrivateName name then
        throwError m!"Cylindrical rigid required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Cylindrical rigid public head has the wrong actual owner: {name}"
      if name == `JainFirst.Pairwise.NativeCylindricalRigid.indexOneQuotient then
        match fullEnv.find? name with
        | some (.defnInfo _) => pure ()
        | _ => throwError m!"Required cylindrical rigid carrier is not a definition: {name}"
      else
        match fullEnv.find? name with
        | some (.thmInfo _) => pure ()
        | _ => throwError m!"Required cylindrical rigid head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical rigid axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (match (fullEnv.find? name).get! with
          | .axiomInfo _ => "axiom"
          | .defnInfo _ => "definition"
          | .thmInfo _ => "theorem"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor")),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_RIGID_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_RIGID_ORIGIN {summary.compress}"
  unless seenRequired.size == 28 do
    throwError "Cylindrical rigid audit must check exactly 28 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("required_theorems", toJson (27 : Nat)),
    ("required_definitions", toJson (1 : Nat)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_RIGID_SUMMARY {summary.compress}"
