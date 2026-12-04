module

public import JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement
import all JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement
public import JainFirst.Pairwise.ConstantComplexPlaneExtension
import all JainFirst.Pairwise.ConstantComplexPlaneExtension
public import JainFirst.Pairwise.ConstantDeterminantPlaneComparison
import all JainFirst.Pairwise.ConstantDeterminantPlaneComparison
public import JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison
import all JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison
import Lean

/-! Exact four-owner support audit. Source hashes are metadata; the separate
guarded runner must bind all source and import artifacts before and after Lean.
This audit does not claim either full native Maslov calibration action. -/

open Lean Elab Command

#check @JainFirst.complexLineSectionWinding_absolute_agreement
#check @JainFirst.Pairwise.isComplexRealForm_fst_of_prod
#check @JainFirst.Pairwise.isComplexRealForm_map_complexEquiv
#check @JainFirst.Pairwise.exists_constant_complex_map_of_fixed_factors
#check @JainFirst.complexLineSectionWinding_pair_eq_of_constantPlaneMap
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePair
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeProjection
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeAbsoluteDegree
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalMap
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_component_height
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleMap
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree_absolute
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree_absolute
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_relative_lifts
#check @JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_two_diagonalDegree_eq_four_poleDegrees

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement,
    `JainFirst.Pairwise.ConstantComplexPlaneExtension,
    `JainFirst.Pairwise.ConstantDeterminantPlaneComparison,
    `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison]
  let expectedSources : Array String := #[
    "feeaf8b3e30fc906f0252ddd15b96e37be04a08e82e237bc3a19643a87dffd0b",
    "a9e37825db3f04885c788f27064fa83fc24b672b3e5d372dca20c668d922169e",
    "6e4501ce3090f7184743dead1c97e217adbb3dee7a396d76975cda8896bcda8e",
    "e339d9f05d36b24acc4be0e62645e30f2974dc934061a8b7e79f117e261973b3"]
  let expectedPublicCounts : Array Nat := #[1, 3, 1, 12]
  let required : Array (Name × Name) := #[
    (`JainFirst.complexLineSectionWinding_absolute_agreement, `JainFirst.Pairwise.ActualDeterminantAbsoluteAgreement),
    (`JainFirst.Pairwise.isComplexRealForm_fst_of_prod, `JainFirst.Pairwise.ConstantComplexPlaneExtension),
    (`JainFirst.Pairwise.isComplexRealForm_map_complexEquiv, `JainFirst.Pairwise.ConstantComplexPlaneExtension),
    (`JainFirst.Pairwise.exists_constant_complex_map_of_fixed_factors, `JainFirst.Pairwise.ConstantComplexPlaneExtension),
    (`JainFirst.complexLineSectionWinding_pair_eq_of_constantPlaneMap, `JainFirst.Pairwise.ConstantDeterminantPlaneComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePair, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeProjection, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEdgeAbsoluteDegree, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalMap, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_component_height, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleMap, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgeDiagonalDegree_absolute, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdgePoleDegree_absolute, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_relative_lifts, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison),
    (`JainFirst.Pairwise.NativeStageCommonTorus.fixedEquatorEdge_two_diagonalDegree_eq_four_poleDegrees, `JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison)]
  unless owners.size == 4 && expectedSources.size == 4 && required.size == 17 do
    throwError "Support4 audit must retain four owners and seventeen public heads"
  let mut seenRequired : Array Name := #[]
  for (name, owner) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate support4 required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required support4 owner is unlisted: {owner}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported support4 public head: {name}"
    if isPrivateName name then
      throwError m!"Required support4 public head is private: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for index in [:owners.size] do
    let owner := owners[index]!
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing support4 actual owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Support4 owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Support4 owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Support4 actual-origin inventory is empty: {owner}"
    let publicNames := required.filter (fun pair ↦ pair.2 == owner)
    unless publicNames.size == expectedPublicCounts[index]! do
      throwError m!"Support4 required public partition changed: {owner}"
    for (name, _) in publicNames do
      unless names.contains name do
        throwError m!"Required support4 head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive support4 axiom in {name}: {axiomName}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (publicNames.any (fun pair ↦ pair.1 == name))),
        ("source_sha256_expected", toJson expectedSources[index]!),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_MASLOV_SUPPORT4_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson publicNames.size),
      ("source_sha256_expected", toJson expectedSources[index]!)]
    logInfo m!"NATIVE_MASLOV_SUPPORT4_ORIGIN {summary.compress}"
