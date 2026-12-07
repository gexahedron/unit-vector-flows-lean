module

public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCuts
public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCore
public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsRetained
public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights
import all JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCuts
import all JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCore
import all JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsRetained
import all JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of prescribed broken-end weights

Every manually named public theorem and definition is checked for its actual
origin, declaration kind and export visibility. The complete actual-origin
inventory includes every private/generated declaration of all four implementation
modules. Each recursively collected axiom must be one of propext, Classical.choice
or Quot.sound; a sorry axiom, local axiom or omitted implementation origin is rejected.

This scope covers the class-free prescribed geometric breaking, its original
physical class conservation, the literal retained-member exponent/quotient-weight
laws, and the original single-selection consumer. Boundary classification,
compactification and collars are not conclusions of this contribution.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCuts, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.physical_body_close_of_shiftedCompactLimit, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_prescribed_movingCuts, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_prescribed_finite_class_subsequence, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCore, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_polygonClass_eq_add_subsequence_of_stripBrokenConverges, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.eventually_polygonClass_eq_add_of_stripBrokenConverges, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsRetained, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.retained_crossIncoming_polygonClass_of_stripBrokenConverges, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.retained_crossIncoming_original_exponents_of_stripBrokenConverges, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.retained_crossIncoming_original_weights_of_stripBrokenConverges, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.SelectedStageBrokenClasses, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.SelectedStageBrokenWeights, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.selectedStageBrokenClasses, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.selectedStageBrokenWeights, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.select_originalPacket_regularCylindricalMembers_brokenWeights, "theorem")])]
  unless scopes.size == 4 do
    throwError "Prescribed cylindrical broken weights audit must check four implementation origins"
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
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated prescribed cylindrical broken weights origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing prescribed cylindrical broken weights implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Prescribed cylindrical broken weights origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Prescribed cylindrical broken weights origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty prescribed cylindrical broken weights actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated prescribed cylindrical broken weights required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported prescribed cylindrical broken weights public head: {name}"
      if isPrivateName name then
        throwError m!"Required prescribed cylindrical broken weights head is private: {name}"
      unless names.contains name do
        throwError m!"Required prescribed cylindrical broken weights head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing prescribed cylindrical broken weights declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating prescribed cylindrical broken weights declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive prescribed cylindrical broken weights axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"SELECTED_CYLINDRICAL_BROKEN_WEIGHTS_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"SELECTED_CYLINDRICAL_BROKEN_WEIGHTS_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 13 do
    throwError "Prescribed cylindrical broken weights audit must check 13 distinct public declaration heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"SELECTED_CYLINDRICAL_BROKEN_WEIGHTS_SUMMARY {summary.compress}"
