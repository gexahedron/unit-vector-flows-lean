module

public import JainFirst.Analysis.NativeCurveLocalFullness
import all JainFirst.Analysis.NativeCurveLocalFullness
public import JainFirst.Native.StripChartIndexTwoRealCoordinate
import all JainFirst.Native.StripChartIndexTwoRealCoordinate
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessTrine
import all JainFirst.Pairwise.NativeCoherentGluingLocalFullnessTrine
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessStage
import all JainFirst.Pairwise.NativeCoherentGluingLocalFullnessStage
public import JainFirst.Native.StripChartKernelBoundRealCoordinate
import all JainFirst.Native.StripChartKernelBoundRealCoordinate
public import JainFirst.Pairwise.NativeBaseStageLocalFullnessKernel
import all JainFirst.Pairwise.NativeBaseStageLocalFullnessKernel
public import JainFirst.Pairwise.NativeBaseStageLocalFullnessProduct
import all JainFirst.Pairwise.NativeBaseStageLocalFullnessProduct
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessBase
import all JainFirst.Pairwise.NativeCoherentGluingLocalFullnessBase
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessAllStages
import all JainFirst.Pairwise.NativeCoherentGluingLocalFullnessAllStages
import Lean

/-!
# Exhaustive audit of native local fullness

Every declaration originating in the nine implementation modules, including
private and generated declarations, is checked recursively against the
standard three axioms. The twenty-eight required public heads have their actual
owners, visibility and declaration kinds checked: twenty-five theorems and three
definitions. The same-origin check prevents an imported substitute from
satisfying an expected public head.

Compiler/source/output provenance is recorded separately. This audit source
alone does not assert compiler acceptance or promote any blueprint action.
-/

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
    (`JainFirst.Analysis.NativeCurveLocalFullness, #[
      (`JainFirst.Analysis.NativeCurveLocalFullness.image_mem_nhds_of_realCoordinate, "theorem"),
      (`JainFirst.Analysis.NativeCurveLocalFullness.subtype_image_mem_nhds_of_realCoordinate, "theorem"),
      (`JainFirst.Analysis.NativeCurveLocalFullness.isOpenMap_of_realCoordinates, "theorem"),
      (`JainFirst.Analysis.NativeCurveLocalFullness.isOpenEmbedding_of_realCoordinates, "theorem")]),
    (`JainFirst.Native.StripChartIndexTwoRealCoordinate, #[
      (`JainFirst.NativeInterface.V2.StripChart.exists_realCoordinate_of_full_index_two, "theorem"),
      (`JainFirst.NativeInterface.V2.StripChart.quotient_zero_eq_stripPoint, "theorem"),
      (`JainFirst.NativeInterface.V2.StripChart.exists_realCoordinate_at_strip_of_full_index_two, "theorem")]),
    (`JainFirst.Pairwise.NativeCoherentGluingLocalFullnessTrine, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineSpatialGluingNativeIndexData.exists_curveData_of_pairAcceptance, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.localFullnessQuotient, "definition"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_localFullnessQuotient, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.localFullness_of_nativeQuotientData, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.localFullness_of_originalPacket, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.localFullness_of_originalPacket_pairClass, "theorem")]),
    (`JainFirst.Pairwise.NativeCoherentGluingLocalFullnessStage, #[
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.selectedStage_exists_realCoordinate_of_index_two, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.stageNativeQuotientRay, "definition"),
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.stageCorrection_proper_localFullness, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.stageCorrection_proper_isOpenEmbedding, "theorem")]),
    (`JainFirst.Native.StripChartKernelBoundRealCoordinate, #[
      (`JainFirst.Analysis.NativeCurveLocalFullness.not_isolated_of_continuous_injective_ray, "theorem"),
      (`JainFirst.NativeInterface.V2.StripChart.isolated_of_full_index_one, "theorem"),
      (`JainFirst.NativeInterface.V2.StripChart.full_index_two_of_kernel_le_two_of_not_isolated, "theorem"),
      (`JainFirst.NativeInterface.V2.StripChart.exists_realCoordinate_at_strip_of_kernel_le_two_of_not_isolated, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageLocalFullnessKernel, #[
      (`JainFirst.Pairwise.NativeBaseStageLocalFullness.exists_originalBaseKernelInjection_to_activeFactors, "theorem")]),
    (`JainFirst.Pairwise.NativeBaseStageLocalFullnessProduct, #[
      (`JainFirst.Pairwise.NativeBaseStageLocalFullness.baseExterior_ker_finrank_le_two_of_retained_index_two, "theorem")]),
    (`JainFirst.Pairwise.NativeCoherentGluingLocalFullnessBase, #[
      (`JainFirst.Pairwise.NativeBaseStageLocalFullness.baseStage_exists_realCoordinate_of_retained_index_two, "theorem")]),
    (`JainFirst.Pairwise.NativeCoherentGluingLocalFullnessAllStages, #[
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.stageRecoveredFullIndexTwo, "definition"),
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.stageCorrection_allStages_exists_realCoordinate, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.stageCorrection_allStages_localFullness, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentGluingLocalFullness.stageCorrection_allStages_isOpenEmbedding, "theorem")])]

  unless expected.size == 9 do
    throwError "Native local-fullness audit must check nine implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 28 do
    throwError "Native local-fullness audit must check twenty-eight required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 25 do
    throwError "Native local-fullness audit must require twenty-five public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 3 do
    throwError "Native local-fullness audit must require three public definitions"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 0 do
    throwError "Native local-fullness audit must require no public structures"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate native local-fullness implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Native local-fullness owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native local-fullness implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native local-fullness owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native local-fullness owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Native local-fullness actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required native local-fullness declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate native local-fullness public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native local-fullness public head: {name}"
      if isPrivateName name then
        throwError m!"Required native local-fullness head is private: {name}"
      unless names.contains name do
        throwError m!"Required native local-fullness head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required native local-fullness head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong native local-fullness declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native local-fullness axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_CURVE_LOCAL_FULLNESS_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_CURVE_LOCAL_FULLNESS_ORIGIN {summary.compress}"
