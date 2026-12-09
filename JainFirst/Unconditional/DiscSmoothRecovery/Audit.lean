module

public import JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryGeometry
public import JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryCore
public import JainFirst.Unconditional.DiscSmoothRecovery.Ordinary
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity
public import JainFirst.Unconditional.DiscSmoothRecovery.Main
public import JainFirst.Unconditional.DiscSmoothRecovery.Consumer
import all JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryGeometry
import all JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryCore
import all JainFirst.Unconditional.DiscSmoothRecovery.Ordinary
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity
import all JainFirst.Unconditional.DiscSmoothRecovery.Main
import all JainFirst.Unconditional.DiscSmoothRecovery.Consumer
import Lean

/-! Exhaustive actual-origin and recursive-axiom audit of same-W disc smooth recovery.
Includes every private/generated declaration, all required public heads and the
unchanged original local-S implementation reused by the common consumer. Only
propext, Classical.choice and Quot.sound are allowed. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryGeometry, #[
      (`JainFirst.Unconditional.DiscSmoothRecovery.ordinary_full_coefficientDomain, "theorem"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.ordinary_offShell_jet_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.ordinary_native_pair_geometry, "theorem"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.ordinary_native_physicalReadout, "definition")]),
    (`JainFirst.Unconditional.DiscSmoothRecovery.OrdinaryCore, #[
      (`JainFirst.Unconditional.DiscSmoothRecovery.NativeOrdinaryTubeZeroRegularity, "definition"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.NativeOrdinaryTubeZeroRegularity.of_heq, "theorem"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.ordinary_native_tube_zero_regular, "theorem")]),
    (`JainFirst.Unconditional.DiscSmoothRecovery.Ordinary, #[
      (`JainFirst.Unconditional.DiscSmoothRecovery.actual_ordinary_measured_zero_regular, "theorem")]),
    (`JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity, #[
      (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular, "theorem")]),
    (`JainFirst.Unconditional.DiscSmoothRecovery.Main, #[
      (`JainFirst.Unconditional.DiscSmoothRecovery.ordinary_regional_zero_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.trine_regional_zero_smooth, "theorem")]),
    (`JainFirst.Unconditional.DiscSmoothRecovery.Consumer, #[
      (`JainFirst.Unconditional.DiscSmoothRecovery.Consumer.original_ordinary_correction_maps_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.Consumer.original_trine_correction_maps_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscSmoothRecovery.Consumer.original_empty_stage_zero_smooth, "theorem")])]
  unless scopes.size == 6 do
    throwError "Disc smooth recovery must audit exactly six implementation origins"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscSmoothRecovery." then
      unless owners.contains imp.module do
        throwError m!"Imported disc smooth-recovery source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated disc smooth-recovery origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc smooth-recovery implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc smooth recovery origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc smooth recovery origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc smooth-recovery actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc smooth-recovery required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc smooth-recovery public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc smooth-recovery head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc smooth-recovery head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc smooth-recovery declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc smooth-recovery declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc smooth-recovery axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_SMOOTH_RECOVERY_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_SMOOTH_RECOVERY_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 14 do
    throwError "Disc smooth recovery must audit exactly 14 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_SMOOTH_RECOVERY_SUMMARY {summary.compress}"
