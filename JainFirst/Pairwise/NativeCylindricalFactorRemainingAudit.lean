module

public import JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry
import all JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingArea
import all JainFirst.Pairwise.NativeCylindricalFactorRemainingArea
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingTangents
import all JainFirst.Pairwise.NativeCylindricalFactorRemainingTangents
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingWinding
import all JainFirst.Pairwise.NativeCylindricalFactorRemainingWinding
public import JainFirst.Pairwise.NativeCylindricalFactorRemaining
import all JainFirst.Pairwise.NativeCylindricalFactorRemaining
public import JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods
import all JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods
import Lean

/-! Exhaustive actual-origin, public export/kind and recursive standard-three
axiom audit of the actual original-stage remaining-factor inclusion, relative
integration, native tangent splitting, determinant winding and even area periods.
The full original graph stage supplies every calibration; none is a premise. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let expected : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeCylindricalFactorRemainingGeometry, #[
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingEmbedding_lagrangian, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingEmbedding_pullback_zero, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageProductParam, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageProductParam_isSmoothEmbedding, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageProductParam_range, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageFullEmbedding, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageFullEmbedding_apply, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageFullEmbedding_range, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingNativeStage_support_isSmoothEmbedding, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageSlice, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageSlice_smooth, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageSlice_mem, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageSlice_mpullback, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageSlicePairMap, "definition")]),
    (`JainFirst.Pairwise.NativeCylindricalFactorRemainingArea, #[
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageSlice_area, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalFactorRemainingTangents, #[
      (`JainFirst.Pairwise.NativeCylindricalFactor.remaining_edgeTangentRegrouping_real_apply, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageProduct_complexTangent, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageFull_complexTangent_map, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStage_nativeTangent_map, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalFactorRemainingWinding, #[
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageDeterminantRegrouping, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageDeterminantRegrouping_apply, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.exists_remainingStageReferenceEquiv, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingStageSlice_maslov, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalFactorRemaining, #[
      (`JainFirst.Pairwise.NativeCylindricalFactor.remaining_factorMaslovArea, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalFactorRemainingPeriods, #[
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingFactorAreaCharacter, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remainingFactorAreaCharacter_even, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remaining_factorArea_eq_character, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalFactor.remaining_factorEvenPeriods, "theorem")])]
  unless expected.size == 6 do
    throwError "Remaining cylindrical factor audit must check six implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 28 do
    throwError "Remaining cylindrical factor audit must check 28 public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate remaining cylindrical factor implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Remaining cylindrical factor owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing remaining cylindrical factor implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Remaining cylindrical factor owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Remaining cylindrical factor owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Remaining cylindrical factor actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required remaining cylindrical factor declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate remaining cylindrical factor public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported remaining cylindrical factor public head: {name}"
      if isPrivateName name then
        throwError m!"Required remaining cylindrical factor head is private: {name}"
      unless names.contains name do
        throwError m!"Required remaining cylindrical factor head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required remaining cylindrical factor head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong remaining cylindrical factor declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive remaining cylindrical factor axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let requiredKind := (required.find? (fun requirement ↦ requirement.1 == name)).map Prod.snd
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf (fullEnv.find? name).get!)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson requiredKind.isSome),
        ("required_kind", toJson requiredKind),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_REMAINING_FACTOR_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CYLINDRICAL_REMAINING_FACTOR_ORIGIN {summary.compress}"
