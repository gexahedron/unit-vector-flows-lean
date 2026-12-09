module

public import JainFirst.Pairwise.CylindricalGraphFredholmTangents
public import JainFirst.Pairwise.CylindricalGraphFredholmEnds
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Pairwise.CylindricalGraphFredholm
public import JainFirst.Pairwise.CylindricalGraphFredholmWeight
import all JainFirst.Pairwise.CylindricalGraphFredholmTangents
import all JainFirst.Pairwise.CylindricalGraphFredholmEnds
import all JainFirst.Pairwise.CylindricalGraphFredholmTransversality
import all JainFirst.Pairwise.CylindricalGraphFredholm
import all JainFirst.Pairwise.CylindricalGraphFredholmWeight
import Lean

/-! Exhaustive actual-origin inventory, explicit public-head checks and recursive
standard-three-axiom audit of the actual cylindrical tangent and full-count
Fredholm attachments, including one joint initial spectral/analytic weight.
No moving-boundary comparison or homotopy Fredholm endpoint is asserted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.CylindricalGraphFredholmTangents, #[
      `JainFirst.Pairwise.CylindricalGraphFredholm.tangent_range_eq_of_local_range,
      `JainFirst.Pairwise.CylindricalGraphFredholm.isCompl_prod,
      `JainFirst.Pairwise.CylindricalGraphFredholm.planar_graph_isCompl_horizontal,
      `JainFirst.Pairwise.CylindricalGraphFredholm.planar_tangent_isCompl_horizontal,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEndParam,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEndParam_isSmoothEmbedding,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEndEmbedding,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEndEmbedding_apply,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEndEmbedding_coe,
      `JainFirst.Pairwise.CylindricalGraphFredholm.movedLowerEmbedding_coe,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEndParam_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEndParam_range,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEnd_tangent_isCompl]),
    (`JainFirst.Pairwise.CylindricalGraphFredholmEnds, #[
      `JainFirst.Pairwise.CylindricalGraphFredholm.graph_horizontal_tangent_isCompl,
      `JainFirst.Pairwise.CylindricalGraphFredholm.compactEnd_selected_range,
      `JainFirst.Pairwise.CylindricalGraphFredholm.selected_fibre_eq_compactEnd_range,
      `JainFirst.Pairwise.CylindricalGraphFredholm.endCylinderDomain,
      `JainFirst.Pairwise.CylindricalGraphFredholm.selectedEnd_mem_domain,
      `JainFirst.Pairwise.CylindricalGraphFredholm.horizontalEndEmbedding,
      `JainFirst.Pairwise.CylindricalGraphFredholm.horizontalEndEmbedding_apply,
      `JainFirst.Pairwise.CylindricalGraphFredholm.horizontalEndEmbedding_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphFredholm.horizontalEndEmbedding_mem_upper,
      `JainFirst.Pairwise.CylindricalGraphFredholm.horizontalEnd_tangent_eq_upper]),
    (`JainFirst.Pairwise.CylindricalGraphFredholmTransversality, #[
      `JainFirst.Pairwise.CylindricalGraphFredholm.selected_crossing_tangent_isCompl,
      `JainFirst.Pairwise.CylindricalGraphFredholm.outgoing_tangent_isCompl,
      `JainFirst.Pairwise.CylindricalGraphFredholm.incoming_tangent_isCompl,
      `JainFirst.Pairwise.CylindricalGraphFredholm.movedLowerParam_reference_eq,
      `JainFirst.Pairwise.CylindricalGraphFredholm.retained_compactEnd_tangent_isCompl,
      `JainFirst.Pairwise.CylindricalGraphFredholm.retained_outgoing_tangent_isCompl,
      `JainFirst.Pairwise.CylindricalGraphFredholm.retained_incoming_tangent_isCompl]),
    (`JainFirst.Pairwise.CylindricalGraphFredholm, #[
      `JainFirst.Pairwise.CylindricalGraphFredholm.outgoing_uniform_sections,
      `JainFirst.Pairwise.CylindricalGraphFredholm.incoming_uniform_sections]),
    (`JainFirst.Pairwise.CylindricalGraphFredholmWeight, #[
      `JainFirst.Pairwise.CylindricalGraphFredholm.ordinaryCountWindow,
      `JainFirst.Pairwise.CylindricalGraphFredholm.exists_joint_count_spectral_weight])]
  unless owners.size == 5 do
    throwError "Cylindrical graph Fredholm audit must have exactly five implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical graph Fredholm owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical graph Fredholm implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical graph Fredholm owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical graph Fredholm owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty cylindrical graph Fredholm actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate cylindrical graph Fredholm required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical graph Fredholm public head: {name}"
      if isPrivateName name then
        throwError m!"Cylindrical graph Fredholm required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Cylindrical graph Fredholm public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical graph Fredholm axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_GRAPH_FREDHOLM_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_GRAPH_FREDHOLM_ORIGIN {summary.compress}"
  unless seenRequired.size == 34 do
    throwError "Cylindrical graph Fredholm audit must check exactly 34 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_GRAPH_FREDHOLM_SUMMARY {summary.compress}"
