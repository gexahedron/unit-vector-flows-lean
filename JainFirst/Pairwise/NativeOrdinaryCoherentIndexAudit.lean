module

public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndex
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexProjection
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexApplication
import all JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass
import all JainFirst.Pairwise.NativeOrdinaryCoherentIndex
import all JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier
import all JainFirst.Pairwise.NativeOrdinaryCoherentIndexProjection
import all JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket
import all JainFirst.Pairwise.NativeOrdinaryCoherentIndexApplication
import Lean

/-! Exhaustive actual-origin audit of the ordinary coherent-family index
consumer. Six implementation origins, all private/generated declarations,
and all twenty-six public heads (one definition and twenty-five theorems) are
checked; only the standard three recursive axioms are admitted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass,
    `JainFirst.Pairwise.NativeOrdinaryCoherentIndex,
    `JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier,
    `JainFirst.Pairwise.NativeOrdinaryCoherentIndexProjection,
    `JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket,
    `JainFirst.Pairwise.NativeOrdinaryCoherentIndexApplication]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedIndex, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass, "definition"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedIndex_base, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedIndex_proper, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.base_index_add_of_polygonClass_add, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedIndex_add_of_polygonClass_add, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedIndex_add_of_originalLocalPacket, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.eventually_base_nativeStrip_index_add, `JainFirst.Pairwise.NativeOrdinaryCoherentIndex, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.eventually_base_nativeStrip_index_two, `JainFirst.Pairwise.NativeOrdinaryCoherentIndex, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_indexAddNeck, `JainFirst.Pairwise.NativeOrdinaryCoherentIndex, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_indexTwoNeck, `JainFirst.Pairwise.NativeOrdinaryCoherentIndex, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_indexTwoNeck_of_originalLocalPacket, `JainFirst.Pairwise.NativeOrdinaryCoherentIndex, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedIndex_eq_one_of_isolated, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.carrier_component_indices_one, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_allStageIndexTwoNeck_of_originalLocalPacket, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_allStageFullDerivativeIndexTwoNeck_of_originalLocalPacket, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.localBaseStrip_polygonClass_add, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexProjection, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.stationary_nativeIndex_eq_zero_of_finiteChain, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedProductChoice_nativeIndices_of_packet, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.base_index_add_of_packet, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.retainedIndex_add_of_packet, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_packetIndexTwoNeck, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_packetFullDerivativeIndexTwoNeck, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_coherentFullDerivativeIndexTwoNeck, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexApplication, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_coherentFullDerivativeIndexTwoOpenRay, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexApplication, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.constructedCoherent_exists_fullDerivativeIndexTwoNeck, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexApplication, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentIndex.exists_coherentFamily_with_continuity_and_fullDerivativeIndexTwo, `JainFirst.Pairwise.NativeOrdinaryCoherentIndexApplication, "theorem")]
  unless owners.size == 6 do
    throwError "Ordinary coherent-index audit must include exactly six implementation owners"
  unless required.size == 26 do
    throwError "Ordinary coherent-index audit must require exactly twenty-six public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 25 do
    throwError "Ordinary coherent-index audit must require exactly twenty-five public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 1 do
    throwError "Ordinary coherent-index audit must require exactly one public definition"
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
      throwError m!"Duplicate ordinary coherent-index implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary coherent-index implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary coherent-index owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary coherent-index owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Ordinary coherent-index owner lacks required public heads: {owner}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate ordinary coherent-index public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required ordinary coherent-index head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported ordinary coherent-index public head: {name}"
    if isPrivateName name then
      throwError m!"Required ordinary coherent-index public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required ordinary coherent-index head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required ordinary coherent-index head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required ordinary coherent-index head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required ordinary coherent-index head has the wrong declaration kind: {name}"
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
      throwError m!"Ordinary coherent-index actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Ordinary coherent-index actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary coherent-index axiom in {name}: {axiomName}"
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
      logInfo m!"ORDINARY_COHERENT_INDEX_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ORDINARY_COHERENT_INDEX_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_COHERENT_INDEX_TOTAL {summary.compress}"
