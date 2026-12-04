module

public import JainFirst.Floer.GraphDiscPiDomain
public import JainFirst.Floer.GraphDiscPiTube
public import JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphCliffordDiscTube
import Lean

/-! Exhaustive actual-origin, exported-head and standard-axiom audit of
the finite native domain regrouping, literal finite product tubes and the
actual full graph Clifford hemisphere application. -/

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
      `JainFirst.NativeInterface.V2.exists_graphCliffordDiscTube_at_originalPoint])]
  unless owners.size == 3 do
    throwError "Graph Clifford native tube audit must have exactly three implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph Clifford native tube owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph Clifford native tube implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph Clifford native tube owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph Clifford native tube owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph Clifford native tube actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph Clifford native tube required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph Clifford native tube public head: {name}"
      if isPrivateName name then
        throwError m!"Graph Clifford native tube required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph Clifford native tube public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph Clifford native tube axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_CLIFFORD_TUBE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_CLIFFORD_TUBE_ORIGIN {summary.compress}"
  unless seenRequired.size == 38 do
    throwError "Graph Clifford native tube audit must check exactly 38 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_CLIFFORD_TUBE_SUMMARY {summary.compress}"
