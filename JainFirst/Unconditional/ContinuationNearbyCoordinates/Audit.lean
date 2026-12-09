module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Compact
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.CompactFamily
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Consumer
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.CoordinateJets
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.EndChords
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetDifference
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetMovingEnds
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetPreglue
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Main
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Moving
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingFamily
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingGeometry
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Paper
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformFrames
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformInverse
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.Compact
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.CompactFamily
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.Consumer
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.CoordinateJets
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.EndChords
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.JetDifference
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.JetMovingEnds
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.JetPreglue
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.Main
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.Moving
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingFamily
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingGeometry
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.Paper
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformFrames
import all JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformInverse
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of continuation nearby coordinates

All implementation origins, private and generated declarations included, are
enumerated by their actual Lean module of origin. Required public heads must
be exported with their expected declaration kind. Every declaration is checked
recursively for axioms; only `propext`, `Classical.choice` and `Quot.sound` are
allowed. This audit supports, and does not replace, independent review of the
original paper contract and exact-source compiler evidence.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.Compact, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.negativeCompact_nearbyCoordinates, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.positiveCompact_nearbyCoordinates, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.CompactFamily, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.CompactNearbyCoordinatesOf, "definition"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.compactNearbyCoordinatesOf, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.Consumer, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.nearby_original_contract, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.CoordinateJets, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.exists_weighted_state_of_coordinates, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.EndChords, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.exists_endChords_of_native, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetDifference, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets, "definition"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.mono_rate, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.of_eventually_equal, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.memLp_difference_of_common_profile_jets, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.EndpointEndJets, "definition"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.fullEndJets_of_endpointSuppliers, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.autonomousEndJets_of_endpointSupplier, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetMovingEnds, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.movingEndpointEndJets_of_actualRates, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.selectedMovingEndpointEndJets, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.ambientTailJets_of_continuationEndJetsAt, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.ambientTailJets_of_continuationFullEndJets, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetPreglue, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.negativePreglue_ambientDifference_memLp, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.positivePreglue_ambientDifference_memLp, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.JetSelectedEnds, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.ordinaryEndpointEndJets, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.ordinaryFinalEndpointEndJets, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.cylindricalPhysicalEndpointEndJets, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.cylindricalFinalEndpointEndJets, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.selectedCompactEndpointEndJets, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.Main, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.NearbyCoordinates, "definition"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.nearbyCoordinates_of_ambientDifference, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.Moving, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.negativeMoving_nearbyCoordinates, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.positiveMoving_nearbyCoordinates, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingFamily, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingNearbyCoordinatesOf, "definition"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.movingNearbyCoordinatesOf, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.MovingGeometry, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.planarGaugeAmbientMotion_native_tangent, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.continuationPhysicalReadout_actual_frame, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.moving_actualReadout_of_fixedCoefficients, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.Paper, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.PaperNearbyCoordinates, "definition"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.originalPacketWeight_pos, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.paperNearbyCoordinates_of_retained, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.paperNearbyCoordinates, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformFrames, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.actualReadout_of_fixedCoefficients, "theorem")]),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformInverse, #[
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.exists_uniformDisplacementInverse, "theorem"),
      (`JainFirst.Unconditional.ContinuationNearbyCoordinates.exists_uniformNativeRecovery, "theorem")])]
  unless scopes.size == 18 do
    throwError "Nearby coordinates must audit exactly 18 implementation origins"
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
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationNearbyCoordinates." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation nearby-coordinate source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated continuation nearby-coordinate origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation nearby-coordinate implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Nearby-coordinate origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Nearby-coordinate origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty continuation nearby-coordinate actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated continuation nearby-coordinate required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported continuation nearby-coordinate public head: {name}"
      if isPrivateName name then
        throwError m!"Required continuation nearby-coordinate head is private: {name}"
      unless names.contains name do
        throwError m!"Required continuation nearby-coordinate head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing continuation nearby-coordinate declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating continuation nearby-coordinate declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation nearby-coordinate axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_NEARBY_COORDINATES_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_NEARBY_COORDINATES_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 41 do
    throwError "Nearby coordinates must audit exactly 41 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_NEARBY_COORDINATES_SUMMARY {summary.compress}"
