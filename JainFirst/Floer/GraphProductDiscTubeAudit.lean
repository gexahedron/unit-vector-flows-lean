module

public import JainFirst.Floer.GraphDiscPiDomain
public import JainFirst.Floer.GraphDiscPiTube
public import JainFirst.Floer.GraphCliffordDiscTube
public import JainFirst.Floer.GraphConstantDiscTube
public import JainFirst.Floer.GraphConstantRoundFactors
public import JainFirst.Floer.GraphDiscRegroupTube
public import JainFirst.Floer.GraphVertexDiscRegroup
public import JainFirst.Floer.GraphVertexDiscTube
public import JainFirst.Floer.GraphStageDiscRegroup
public import JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphConstantRoundFactors
import all JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.GraphVertexDiscTube
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Floer.GraphStageDiscTube
import Lean

/-! Exhaustive actual-origin, exported-head and standard-axiom audit of
the full native graph-disc product tubes, actual constant factors and
exact original stage/vertex marked-disc attachments. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphDiscPiDomain, #[
      `JainFirst.NativeInterface.V2.graphDiscJetMap_comp,
      `JainFirst.NativeInterface.V2.graphDiscJetMap_id,
      `JainFirst.NativeInterface.V2.graphDiscJetMap_zero,
      `JainFirst.NativeInterface.V2.graphDiscPiPlanes,
      `JainFirst.NativeInterface.V2.mem_graphDiscPiPlanes,
      `JainFirst.NativeInterface.V2.graphDiscPiSplitL,
      `JainFirst.NativeInterface.V2.graphDiscPiInsertL,
      `JainFirst.NativeInterface.V2.graphDiscPiJoinL,
      `JainFirst.NativeInterface.V2.graphDiscPiSplitL_insert,
      `JainFirst.NativeInterface.V2.graphDiscPiSplitL_injective,
      `JainFirst.NativeInterface.V2.graphDiscPiSplitL_join,
      `JainFirst.NativeInterface.V2.graphDiscPiJoinL_split,
      `JainFirst.NativeInterface.V2.graphDiscPiDomainEquiv,
      `JainFirst.NativeInterface.V2.graphDiscPiDomainEquiv_val]),
    (`JainFirst.Floer.GraphDiscPiTube, #[
      `JainFirst.NativeInterface.V2.graphDiscPiValue,
      `JainFirst.NativeInterface.V2.graphDiscPiValue_apply,
      `JainFirst.NativeInterface.V2.graphDiscPi_represented,
      `JainFirst.NativeInterface.V2.graphDiscPi_represented_iff,
      `JainFirst.NativeInterface.V2.graphDiscPiMap,
      `JainFirst.NativeInterface.V2.exists_graphDiscPi_tubularRealization]),
    (`JainFirst.Floer.GraphCliffordDiscTube, #[
      `JainFirst.NativeInterface.V2.graphCliffordFactorPlanes,
      `JainFirst.NativeInterface.V2.graphCliffordFactorRegion,
      `JainFirst.NativeInterface.V2.graphCliffordFactorCore,
      `JainFirst.NativeInterface.V2.graphCliffordHemispherePhase,
      `JainFirst.NativeInterface.V2.graphCliffordFactorMap,
      `JainFirst.NativeInterface.V2.graphCliffordFactor_tubularRealization,
      `JainFirst.NativeInterface.V2.graphCliffordFactorMap_zero,
      `JainFirst.NativeInterface.V2.graphCliffordDiscPlanes,
      `JainFirst.NativeInterface.V2.GraphCliffordDiscDomain,
      `JainFirst.NativeInterface.V2.graphCliffordDiscMap,
      `JainFirst.NativeInterface.V2.exists_graphCliffordDiscTube,
      `JainFirst.NativeInterface.V2.graphCliffordDiscMap_zero,
      `JainFirst.NativeInterface.V2.graphCliffordOriginalPoint,
      `JainFirst.NativeInterface.V2.graphCliffordDiscMap_zero_originalInsertion,
      `JainFirst.NativeInterface.V2.graphCliffordOriginalPoint_surjective,
      `JainFirst.NativeInterface.V2.graphCliffordOriginalPoint_phase,
      `JainFirst.NativeInterface.V2.graphCliffordDiscMap_zero_standardDisc,
      `JainFirst.NativeInterface.V2.exists_graphCliffordDiscTube_at_originalPoint]),
    (`JainFirst.Floer.GraphConstantDiscTube, #[
      `JainFirst.NativeInterface.V2.graphConstantDiscNativeEquiv,
      `JainFirst.NativeInterface.V2.graphConstantDiscValue,
      `JainFirst.NativeInterface.V2.graphConstantDiscValue_represented,
      `JainFirst.NativeInterface.V2.graphConstantDiscValue_mem_boundary,
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscTube_fromChart,
      `JainFirst.NativeInterface.V2.exists_graphConstantDiscTube_of_totallyReal]),
    (`JainFirst.Floer.GraphConstantRoundFactors, #[
      `JainFirst.NativeInterface.V2.graphConstantTrinePlanes,
      `JainFirst.NativeInterface.V2.exists_graphConstantTrineDiscTube,
      `JainFirst.NativeInterface.V2.graphConstantAntidiagonalPlanes,
      `JainFirst.NativeInterface.V2.exists_graphConstantAntidiagonalDiscTube]),
    (`JainFirst.Floer.GraphDiscRegroupTube, #[
      `JainFirst.NativeInterface.V2.graphDiscRegroupPlanes,
      `JainFirst.NativeInterface.V2.graphDiscRegroupDomain,
      `JainFirst.NativeInterface.V2.graphDiscRegroup_tube,
      `JainFirst.NativeInterface.V2.graphDiscRegroup_neighbourhood,
      `JainFirst.NativeInterface.V2.graphDiscTube_core_smooth]),
    (`JainFirst.Floer.GraphVertexDiscRegroup, #[
      `JainFirst.NativeInterface.V2.graphVertexRegroupEquiv,
      `JainFirst.NativeInterface.V2.graphVertexRegroupLinear,
      `JainFirst.NativeInterface.V2.graphVertexRegroupDiffeomorph,
      `JainFirst.NativeInterface.V2.graphVertexRegroup_mfderiv,
      `JainFirst.NativeInterface.V2.graphVertexRegroup_originalInsertion]),
    (`JainFirst.Floer.GraphVertexDiscTube, #[
      `JainFirst.NativeInterface.V2.graphVertexDiscFactorPlanes,
      `JainFirst.NativeInterface.V2.graphVertexDiscPlanes,
      `JainFirst.NativeInterface.V2.exists_graphVertexDiscTube,
      `JainFirst.NativeInterface.V2.exists_graphVertexNativeFibreTube]),
    (`JainFirst.Floer.GraphStageDiscRegroup, #[
      `JainFirst.NativeInterface.V2.graphStageRegroupEquiv,
      `JainFirst.NativeInterface.V2.graphStageRegroupLinear,
      `JainFirst.NativeInterface.V2.graphStageRegroupDiffeomorph,
      `JainFirst.NativeInterface.V2.graphStageRegroup_mfderiv]),
    (`JainFirst.Floer.GraphStageDiscTube, #[
      `JainFirst.NativeInterface.V2.graphStageEquatorPairPlanes,
      `JainFirst.NativeInterface.V2.exists_graphStageEquatorPairTube,
      `JainFirst.NativeInterface.V2.graphStageDiscFactorPlanes,
      `JainFirst.NativeInterface.V2.graphStageDiscPlanes,
      `JainFirst.NativeInterface.V2.exists_graphStageDiscTube,
      `JainFirst.NativeInterface.V2.exists_graphStageNativeFibreTube])]
  unless owners.size == 10 do
    throwError "Graph product native tube audit must have exactly ten implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph product native tube owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph product native tube implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph product native tube owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph product native tube owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph product native tube actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph product native tube required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph product native tube public head: {name}"
      if isPrivateName name then
        throwError m!"Graph product native tube required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph product native tube public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph product native tube axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_PRODUCT_TUBE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_PRODUCT_TUBE_ORIGIN {summary.compress}"
  unless seenRequired.size == 72 do
    throwError "Graph product native tube audit must check exactly 72 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_PRODUCT_TUBE_SUMMARY {summary.compress}"
