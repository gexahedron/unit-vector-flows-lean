module

public import JainFirst.Unconditional.DiscSliceCoordinates.InverseGeometry
public import JainFirst.Unconditional.DiscSliceCoordinates.Inverse
public import JainFirst.Unconditional.DiscSliceCoordinates.Decay
public import JainFirst.Unconditional.DiscSliceCoordinates.Completion
public import JainFirst.Unconditional.DiscSliceCoordinates.EndCoordinates
public import JainFirst.Unconditional.DiscSliceCoordinates.Main
public import JainFirst.Unconditional.DiscSliceCoordinates.Consumer
import all JainFirst.Unconditional.DiscSliceCoordinates.InverseGeometry
import all JainFirst.Unconditional.DiscSliceCoordinates.Inverse
import all JainFirst.Unconditional.DiscSliceCoordinates.Decay
import all JainFirst.Unconditional.DiscSliceCoordinates.Completion
import all JainFirst.Unconditional.DiscSliceCoordinates.EndCoordinates
import all JainFirst.Unconditional.DiscSliceCoordinates.Main
import all JainFirst.Unconditional.DiscSliceCoordinates.Consumer
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of disc-face coordinates

Enumerate every declaration actually originating in the implementation,
including private and generated declarations. Check every required public
head's origin, visibility and kind. Recursive axioms are restricted to
`propext`, `Classical.choice` and `Quot.sound`.

All seven implementation origins are inventoried, including the expanded
original-contract consumer. The actual retained-family statement and the
executed artifact evidence also require independent review.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscSliceCoordinates.InverseGeometry, #[
      (`JainFirst.Unconditional.DiscSliceCoordinates.ambient_uniformlyLocallyConnected, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.exists_uniform_spatial_inverse_radius, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.continuousOn_spatial_inverse_field, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.exists_continuous_spatial_inverse_field, "theorem")]),
    (`JainFirst.Unconditional.DiscSliceCoordinates.Inverse, #[
      (`JainFirst.Unconditional.DiscSliceCoordinates.exists_ordinary_smooth_inverse_fields, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.exists_trine_smooth_inverse_fields, "theorem")]),
    (`JainFirst.Unconditional.DiscSliceCoordinates.Decay, #[
      (`JainFirst.Unconditional.DiscSliceCoordinates.difference_firstJet_decay_of_common_tails, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.ordinary_preglue_difference_decay, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.trine_preglue_difference_decay, "theorem")]),
    (`JainFirst.Unconditional.DiscSliceCoordinates.Completion, #[
      (`JainFirst.Unconditional.DiscSliceCoordinates.coordinate_firstJet_decay_of_compact_readback, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.exists_conformal_state_of_exp_decay, "theorem")]),
    (`JainFirst.Unconditional.DiscSliceCoordinates.EndCoordinates, #[
      (`JainFirst.Unconditional.DiscSliceCoordinates.ordinary_coordinate_firstJet_decay, "theorem"),
      (`JainFirst.Unconditional.DiscSliceCoordinates.trine_coordinate_firstJet_decay, "theorem")]),
    (`JainFirst.Unconditional.DiscSliceCoordinates.Main, #[
      (`JainFirst.Unconditional.DiscSliceCoordinates.exists_joint_original_coordinates, "theorem")]),
    (`JainFirst.Unconditional.DiscSliceCoordinates.Consumer, #[
      (`JainFirst.Unconditional.DiscSliceCoordinates.retained_joint_coordinates_original_contract, "theorem")])]
  unless scopes.size == 7 do
    throwError "Disc-face coordinates must audit exactly seven implementation origins"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscSliceCoordinates." then
      unless owners.contains imp.module do
        throwError m!"Imported disc-face coordinate source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated disc-face coordinate origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc-face coordinate implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc-face coordinate origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc-face coordinate origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc-face coordinate actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc-face coordinate required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc-face coordinate public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc-face coordinate head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc-face coordinate head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc-face coordinate declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc-face coordinate declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc-face coordinate axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_SLICE_COORDINATES_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_SLICE_COORDINATES_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 15 do
    throwError "Disc-face coordinates must audit exactly fifteen required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_SLICE_COORDINATES_SUMMARY {summary.compress}"
