module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.UpperTransport
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.View
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Class
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Retained
public import JainFirst.Unconditional.AutonomousContinuationWeights.Matrix
public import JainFirst.Unconditional.AutonomousContinuationWeights.Consumer
import all JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.UpperTransport
import all JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.View
import all JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Class
import all JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation
import all JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Retained
import all JainFirst.Unconditional.AutonomousContinuationWeights.Matrix
import all JainFirst.Unconditional.AutonomousContinuationWeights.Consumer
import Lean

/-! Exhaustive actual-origin, exported-head, declaration-kind and recursive-axiom
audit of the original autonomous continuation coefficient construction, its named
native quotient attachment and independent original-contract consumers. All five
preexisting implementation modules are included unchanged. Required types are
recorded as complete elaborated Expr representations. Only the standard three
axioms are admitted. Compiler acceptance does not replace contract/evidence review. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def autonomousWeightsAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => autonomousWeightsAuditEraseIndent f
  | .append f g =>
      .append (autonomousWeightsAuditEraseIndent f) (autonomousWeightsAuditEraseIndent g)
  | .group f behavior => .group (autonomousWeightsAuditEraseIndent f) behavior
  | .tag n f => .tag n (autonomousWeightsAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.UpperTransport, #[
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperChord, "definition"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperChord_val, "theorem"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperStrip, "definition"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retagUpperStrip_map, "theorem")]),
    (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.View, #[
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientView, "definition"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientView_map, "theorem"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientView_readback, "theorem")]),
    (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Class, #[
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientClass_eq_movingClassMap, "theorem")]),
    (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation, #[
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.installedClassWeight, "definition"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.installedContinuationWeight, "definition"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousContinuationWeight_eq_movingWeight, "theorem")]),
    (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Retained, #[
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retained_outgoing_autonomous_continuation_weight, "theorem"),
      (`JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.retained_incoming_autonomous_continuation_weight, "theorem")]),
    (`JainFirst.Unconditional.AutonomousContinuationWeights.Matrix, #[
      (`JainFirst.Unconditional.AutonomousContinuationWeights.native_continuation_weight_eq_retainedMovingWeight, "theorem"),
      (`JainFirst.Unconditional.AutonomousContinuationWeights.nativeContinuationModuliWeight, "definition"),
      (`JainFirst.Unconditional.AutonomousContinuationWeights.nativeContinuationModuliWeight_mk, "theorem"),
      (`JainFirst.Unconditional.AutonomousContinuationWeights.nativeContinuationModuliWeight_eq_retainedMovingWeight, "theorem"),
      (`JainFirst.Unconditional.AutonomousContinuationWeights.retained_outgoing_weight_eq, "theorem"),
      (`JainFirst.Unconditional.AutonomousContinuationWeights.retained_incoming_weight_eq, "theorem")]),
    (`JainFirst.Unconditional.AutonomousContinuationWeights.Consumer, #[
      (`JainFirst.Unconditional.AutonomousContinuationWeights.Consumer.original_retained_outgoing_weight, "theorem"),
      (`JainFirst.Unconditional.AutonomousContinuationWeights.Consumer.original_retained_incoming_weight, "theorem")])]
  unless scopes.size == 7 do
    throwError "Autonomous weights must audit exactly seven implementation origins"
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
    if (imp.module.toString.startsWith "JainFirst.Unconditional.CylindricalAutonomousContinuationWeights." ||
        imp.module.toString.startsWith "JainFirst.Unconditional.AutonomousContinuationWeights.") then
      unless owners.contains imp.module do
        throwError m!"Imported autonomous weights source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated autonomous weights origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing autonomous weights implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Autonomous weights origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Autonomous weights origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty autonomous weights actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated autonomous weights required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported autonomous weights public head: {name}"
      if isPrivateName name then
        throwError m!"Required autonomous weights head is private: {name}"
      unless names.contains name do
        throwError m!"Required autonomous weights head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing autonomous weights declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating autonomous weights declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive autonomous weights axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((autonomousWeightsAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"AUTONOMOUS_WEIGHTS_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"AUTONOMOUS_WEIGHTS_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 21 do
    throwError "Autonomous weights must audit exactly 21 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"AUTONOMOUS_WEIGHTS_SUMMARY {summary.compress}"
