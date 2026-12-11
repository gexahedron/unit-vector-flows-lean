module

public import JainFirst.Unconditional.DiscPhysicalNormalization.OriginalRetuneCompactFeature
import all JainFirst.Unconditional.DiscPhysicalNormalization.OriginalRetuneCompactFeature
public import JainFirst.Unconditional.DiscPhysicalNormalization.OriginalRetuneCompactDiscSlot
import all JainFirst.Unconditional.DiscPhysicalNormalization.OriginalRetuneCompactDiscSlot
import Lean

/-!
# Original disc approach retune: differentiated-clock diagnostic actual-origin audit

Audits the exact selected implementation origins, not a new blueprint action.
Each origin is imported both publicly and with private declarations. The
required head inventory checks visibility, kind and actual owning module.
Every originating declaration, including generated and private constants,
is independently checked for recursive axioms. The output below the
summary prints the required declaration types for separate review.
Compiler-unrun private source candidate.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscPhysicalNormalization.OriginalRetuneCompactFeature, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff_rescaledPoint_literal, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompactFeature, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_originalRetuneCompactFeature, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures_rescaledPoint_literal, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.OriginalRetuneCompactDiscSlot, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompact_uniqueDiff, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompactAmbient, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_originalRetuneCompactAmbient, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompactDiscSlot, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuousOn_originalRetuneCompactDiscSlot, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientOperator_rescaledPoint_scale_eq, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneClockAxis, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockField_rescaledPoint_scale_eq, "theorem")])]
  unless scopes.size == 2 do
    throwError "Wrong number of disc approach retune implementation origins"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscPhysicalNormalization." then
      unless owners.contains imp.module do
        throwError m!"Imported disc approach retune source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated disc approach retune origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc approach retune implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc approach retune origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc approach retune origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc approach retune actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc approach retune required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc approach retune public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc approach retune head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc approach retune head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc approach retune declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc approach retune declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc approach retune axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_APPROACH_RETUNE_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_APPROACH_RETUNE_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 12 do
    throwError "Wrong number of required disc approach retune public heads"
  let summary := Json.mkObj [
    ("stage", toJson "differentiated-clock diagnostic"),
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_APPROACH_RETUNE_SUMMARY {summary.compress}"

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

#check @JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff_rescaledPoint_literal
#check @JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompactFeature
#check @JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_originalRetuneCompactFeature
#check @JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures_rescaledPoint_literal
#check @JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompact_uniqueDiff
#check @JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompactAmbient
#check @JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_originalRetuneCompactAmbient
#check @JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneCompactDiscSlot
#check @JainFirst.Unconditional.DiscPhysicalNormalization.continuousOn_originalRetuneCompactDiscSlot
#check @JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientOperator_rescaledPoint_scale_eq
#check @JainFirst.Unconditional.DiscPhysicalNormalization.originalRetuneClockAxis
#check @JainFirst.Unconditional.DiscPhysicalNormalization.discClockField_rescaledPoint_scale_eq
