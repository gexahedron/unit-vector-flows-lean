module

public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityTube
public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityValues
public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuity
public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily
public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityApplication
import all JainFirst.Pairwise.NativeOrdinaryCoherentContinuityTube
import all JainFirst.Pairwise.NativeOrdinaryCoherentContinuityValues
import all JainFirst.Pairwise.NativeOrdinaryCoherentContinuity
import all JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily
import all JainFirst.Pairwise.NativeOrdinaryCoherentContinuityApplication
import Lean

/-!
# Exhaustive original ordinary coherent continuity audit

All five implementation origins, including every private and generated
declaration, are checked recursively for only the standard three axioms.
The twenty-three required public heads have their literal origin, export
status and declaration kind checked (eighteen theorems and five definitions).
The actual coherent-family application uses its literal general projection
and the published continuity of its unchanged original gauge coordinates.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityTube,
    `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityValues,
    `JainFirst.Pairwise.NativeOrdinaryCoherentContinuity,
    `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily,
    `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityApplication]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.restored_compactTube_eq_neckCore, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityTube, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_twisted_compactTube, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityTube, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.dist_twistedCompactValues_le_dist_readers, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityValues, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.twistedCompactValues, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityValues, "definition"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_twistedCompactValues, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityValues, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_physicalMap_of_fixedSource, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuity, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_pairNativeStrip_map_of_fixedSource, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuity, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.pairSourceNeighborhood, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "definition"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.isOpen_pairSourceNeighborhood, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.mem_pairSourceNeighborhood, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.pairSourceParameter, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "definition"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_pairSourceParameter, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.pairSourceCoordinates, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "definition"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.LocallyContinuousPairCoordinates, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "definition"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.locallyContinuousPairCoordinates_of_continuous, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_pairNativeStrip_map_on_ray, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_pairNativeStrip_on_ray, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_pairQuotient_on_ray, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_stageNativeStrip_map_on_ray, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentContinuity.continuous_stageNativeStrip_map_on_open_ray, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily, "theorem"),
    (`JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_nativeStrip_map_on_ray, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityApplication, "theorem"),
    (`JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_nativeStrip_map_on_open_ray, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityApplication, "theorem"),
    (`JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.continuous_nativeStrip_map, `JainFirst.Pairwise.NativeOrdinaryCoherentContinuityApplication, "theorem")]
  unless owners.size == 5 do
    throwError "Ordinary coherent continuity audit must include exactly five implementation owners"
  unless required.size == 23 do
    throwError "Ordinary coherent continuity audit must require exactly twenty-three public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 18 do
    throwError "Ordinary coherent continuity audit must require exactly eighteen public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 5 do
    throwError "Ordinary coherent continuity audit must require exactly five public definitions"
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
      throwError m!"Duplicate ordinary coherent continuity implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary coherent continuity implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary coherent continuity owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary coherent continuity owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Ordinary coherent continuity owner lacks required public heads: {owner}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate ordinary coherent continuity public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required ordinary coherent continuity head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported ordinary coherent continuity public head: {name}"
    if isPrivateName name then
      throwError m!"Required ordinary coherent continuity public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required ordinary coherent continuity head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required ordinary coherent continuity head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required ordinary coherent continuity head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required ordinary coherent continuity head has the wrong declaration kind: {name}"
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
      throwError m!"Ordinary coherent continuity actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Ordinary coherent continuity actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary coherent continuity axiom in {name}: {axiomName}"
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
      logInfo m!"ORDINARY_COHERENT_CONTINUITY_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ORDINARY_COHERENT_CONTINUITY_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_COHERENT_CONTINUITY_TOTAL {summary.compress}"
