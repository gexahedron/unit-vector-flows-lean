module

public import JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets
public import JainFirst.Unconditional.DiscRawFullConvergence.Assembly
public import JainFirst.Unconditional.DiscRawFullConvergence.NativeRecovery
public import JainFirst.Unconditional.DiscRawFullConvergence.Configuration
public import JainFirst.Unconditional.DiscRawFullConvergence.EnergyClass
public import JainFirst.Unconditional.DiscRawFullConvergence.SameMap
public import JainFirst.Unconditional.DiscRawFullConvergence.Faces
public import JainFirst.Unconditional.DiscRawFullConvergence.Paper
public import JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit
import all JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets
import all JainFirst.Unconditional.DiscRawFullConvergence.Assembly
import all JainFirst.Unconditional.DiscRawFullConvergence.NativeRecovery
import all JainFirst.Unconditional.DiscRawFullConvergence.Configuration
import all JainFirst.Unconditional.DiscRawFullConvergence.EnergyClass
import all JainFirst.Unconditional.DiscRawFullConvergence.SameMap
import all JainFirst.Unconditional.DiscRawFullConvergence.Faces
import all JainFirst.Unconditional.DiscRawFullConvergence.Paper
import all JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit
import Lean

/-!
# Exhaustive finite audit of raw disc full convergence

Every actual declaration from the eight implementation origins and the
independent ContractAudit origin is checked,
including private and compiler-generated declarations. Required public heads
must have their recorded owner, kind and export visibility. Owned axioms,
unsafe/partial declarations and sorry expressions are rejected; recursive
axioms are restricted to propext, Classical.choice and Quot.sound.

The complete finite ledger avoids expanding shared kernel expressions into
unbounded repeated text. Source and six-facet compiler evidence bind the
actual declarations. The independent ContractAudit checks the original
public theorem types in the kernel. Neither this ledger nor cache admission
alone substitutes for original-contract and paper review.
-/

open Lean Elab Command

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets, "inductive"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets.mk, "constructor"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets.limit_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets.eventual_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets.values, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets.chart_jets, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.eventually_mapsTo_of_uniform_values, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.allChartMapConverges_of_physicalDiscJets, "theorem")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.Assembly, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.faceHalfPlaneMap, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.faceHalfPlaneMap_faceRepOut, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.physicalFaceGauges, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence, "inductive"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.mk, "constructor"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.root_jets, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.disc_jets, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.equations, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.exact_energy, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.original_class, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.root_node_avoid, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.parametrizedConverges, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalFaceSequence.fullConverges, "theorem")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.NativeRecovery, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.measuredMap_boundary, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.measuredStrip, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryRecoveredStrip, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineRecoveredStrip, "definition")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.Configuration, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.recovery_nonstationary_of_energy_pos, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredStrip_eq_of_map_eq, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredConfiguration, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredConfiguration_readback, "theorem")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.EnergyClass, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryFaceDiscClass, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryFace_energy_of_class, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryFace_energy_pos_of_class, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineFace_energy_of_class, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineFace_energy_pos_of_class, "theorem")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.SameMap, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.stripJetConvergesOff_of_eqOn, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredSequence, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredSequence_strip, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredSequence_energy, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredSequence_class, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredSequence_level_readback, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.stationaryFill_level_readback, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.recoveredSequence_fullConverges_of_physicalJets, "theorem")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.Faces, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.originalNode, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.originalNodeFlag, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.originalNodeFlag_mem_side, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.stripCoordC_originalNodeFlag, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.originalRescaling_eq, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryStationaryFace, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryStationaryFace_upper, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryStationaryFace_node_mem, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryStationaryFace_markedReadout, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryStationaryFace_area, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryStationaryFace_class, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineStationaryFace, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineStationaryFace_upper, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineStationaryFace_node_mem, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineStationaryFace_markedReadout, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineStationaryFace_area, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineStationaryFace_class, "theorem")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.Paper, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.OriginalFaceEquationClauses, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryRawStripSequence, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryRawStripSequence_map, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryRawConfigurations, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryRawSequence_fullConverges, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineRawStripSequence, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineRawStripSequence_map, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineRawConfigurations, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.trineRawSequence_fullConverges, "theorem")]),
    (`JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit, #[
      (`JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.OriginalPhysicalJets, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.originalPhysicalJets_iff, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.OriginalEquationsAtPhysicalWindows, "definition"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.originalEquationsAtPhysicalWindows_iff, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.ordinaryOriginalContract, "theorem"),
      (`JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.trineOriginalContract, "theorem")])]
  unless scopes.size == 9 do
    throwError "Raw disc full convergence must audit exactly nine owned origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  for owner in fullEnv.header.moduleNames do
    if owner.toString.startsWith "JainFirst.Unconditional.DiscRawFullConvergence." then
      unless owners.contains owner do
        throwError m!"Imported raw disc full convergence origin absent from inventory: {owner}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  let mut bodyCount := 0
  let mut publicCount := 0
  let mut valueCount := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Empty raw disc full convergence public-head inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated raw disc full convergence origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing raw disc full convergence implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Raw disc full convergence origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Raw disc full convergence origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty raw disc full convergence actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated raw disc full convergence required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported raw disc full convergence public head: {name}"
      if isPrivateName name then
        throwError m!"Required raw disc full convergence head is private: {name}"
      unless names.contains name do
        throwError m!"Required raw disc full convergence head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing raw disc full convergence declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut originBodies := 0
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating raw disc full convergence declaration: {name}"
      if kindOf info == "axiom" then
        throwError m!"Owned raw disc full convergence axiom is forbidden: {name}"
      if info.isUnsafe then
        throwError m!"Unsafe raw disc full convergence declaration is forbidden: {name}"
      if info.isPartial then
        throwError m!"Partial raw disc full convergence declaration is forbidden: {name}"
      if info.type.hasSorry then
        throwError m!"Sorry in raw disc full convergence declaration type: {name}"
      if let some value := info.value? true then
        if value.hasSorry then
          throwError m!"Sorry in raw disc full convergence declaration value: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive raw disc full convergence axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let body : Option Expr :=
        match info with
        | .defnInfo value => some value.value
        | .opaqueInfo value => some value.value
        | _ => none
      if body.isSome then
        originBodies := originBodies + 1
      if (info.value? true).isSome then
        valueCount := valueCount + 1
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("has_value", toJson ((info.value? true).isSome)),
        ("has_definition_body", toJson body.isSome),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_RAW_FULL_CONVERGENCE_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    let originPublic := (names.filter publicEnv.contains).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    publicCount := publicCount + originPublic
    bodyCount := bodyCount + originBodies
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("public", toJson originPublic),
      ("required_public", toJson required.size),
      ("definition_bodies", toJson originBodies)]
    logInfo m!"DISC_RAW_FULL_CONVERGENCE_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 74 do
    throwError "Raw disc full convergence must audit exactly 74 required public heads"
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets,
      `JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.originalPhysicalJets_iff,
      "original-physical-jet-input"),
    (`JainFirst.Unconditional.DiscRawFullConvergence.OriginalFaceEquationClauses,
      `JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.originalEquationsAtPhysicalWindows_iff,
      "original-physical-window-equations"),
    (`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryRawSequence_fullConverges,
      `JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.ordinaryOriginalContract,
      "original-ordinary-raw-family"),
    (`JainFirst.Unconditional.DiscRawFullConvergence.trineRawSequence_fullConverges,
      `JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit.trineOriginalContract,
      "original-trine-raw-family")]
  for (declaration, certificate, contractId) in contracts do
    unless checkedPublic.contains declaration && checkedPublic.contains certificate do
      throwError m!"Contract row refers to a head outside the audited public inventory: {declaration}"
    let some info := fullEnv.find? certificate
      | throwError m!"Missing original-contract certificate: {certificate}"
    unless kindOf info == "theorem" do
      throwError m!"Original-contract certificate must be a theorem: {certificate}"
    let row := Json.mkObj [
      ("declaration", toJson declaration.toString),
      ("contract_declaration", toJson certificate.toString),
      ("contract_id", toJson contractId),
      ("checked", toJson true)]
    logInfo m!"DISC_RAW_FULL_CONVERGENCE_CONTRACT {row.compress}"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("contracts", toJson contracts.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("public", toJson publicCount),
    ("has_value", toJson valueCount),
    ("required_public", toJson checkedPublic.size),
    ("definition_bodies", toJson bodyCount),
    ("no_owned_axioms", toJson true),
    ("no_unsafe", toJson true),
    ("no_partial", toJson true),
    ("no_sorry", toJson true),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_RAW_FULL_CONVERGENCE_SUMMARY {summary.compress}"
