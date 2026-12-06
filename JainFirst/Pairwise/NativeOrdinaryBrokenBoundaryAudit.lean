module

public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamily
public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyCounts
public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyAllStageCounts
public import JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryWeights
public import JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryFaces
import all JainFirst.Pairwise.NativeOrdinaryCorrectionFamily
import all JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyCounts
import all JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyAllStageCounts
import all JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryWeights
import all JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryFaces
import Lean

/-! Exhaustive actual-origin, exported-head, declaration-kind and recursive
standard-axiom audit of the complete original proper-stage correction family,
the whole original all-stage finite counts, the exact original quotient
coefficient products and their actual class-labelled index-two interiors. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeOrdinaryCorrectionFamily, #[
      (`JainFirst.Pairwise.NativeRestoredStage.retainedRegular_properStageBrokenConfigurations_finite,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.exists_retainedRegular_correctionFamily, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedRegular_correctionFamily, "definition")]),
    (`JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyCounts, #[
      (`JainFirst.Pairwise.NativeRestoredStage.retainedRegular_properStageCounts, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedRegular_properStageCounts_datum, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedRegular_properStageCounts_exponent, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyAllStageCounts, #[
      (`JainFirst.Pairwise.NativeRestoredStage.originalPacket_retainedRegular_stageCounts, "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.originalPacket_retainedRegular_stageCounts_datum, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.originalPacket_retainedRegular_stageCounts_exponent, "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.originalPacket_retainedRegular_stageCounts_eq_proper,
        "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryWeights, #[
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.leftRepresentative_polygonClass,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.rightRepresentative_polygonClass,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_polygonClass_add,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_stageExponent_add,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_unitMonomial_mul,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_stageWeight_mul,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_canonicalStageCounts_weight_mul,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_retainedRegular_properStageCounts_weight_mul,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.retainedRegular_correctionFamily_weight_mul,
        "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryFaces, #[
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.boundaryFace,
        "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.ProperStageBrokenConfigurations.boundaryFace_class,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_boundaryFace_class,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotient_boundaryFace_weight,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.nativeStrip_index_two,
        "theorem"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotientIndexTwoInterior,
        "definition"),
      (`JainFirst.Pairwise.NativeRestoredStage.RetainedStageCorrectionFiniteData.quotientIndexTwoInterior_val,
        "theorem")])]
  unless owners.size == 5 do
    throwError "Ordinary broken-boundary audit requires exactly five implementation origins"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let kind : ConstantInfo → String
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary broken-boundary owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary broken-boundary owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary broken-boundary owner must be directly public-imported: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary broken-boundary owner must be directly import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty ordinary broken-boundary actual-origin inventory: {owner}"
    for (name, expectedKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate ordinary broken-boundary required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported ordinary broken-boundary public head: {name}"
      if isPrivateName name then
        throwError m!"Required ordinary broken-boundary head is private: {name}"
      unless names.contains name do
        throwError m!"Ordinary broken-boundary head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some ci =>
        unless kind ci == expectedKind do
          throwError m!"Wrong ordinary broken-boundary declaration kind for {name}: {kind ci}"
      | none => throwError m!"Missing ordinary broken-boundary declaration: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary broken-boundary axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ORDINARY_BROKEN_BOUNDARY_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ORDINARY_BROKEN_BOUNDARY_ORIGIN {summary.compress}"
  unless seenRequired.size == 26 do
    throwError "Ordinary broken-boundary audit must check twenty-six explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_BROKEN_BOUNDARY_SUMMARY {summary.compress}"
