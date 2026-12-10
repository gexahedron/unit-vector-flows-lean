module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Selection
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Index
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Native
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Original
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Construct
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Core
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Compact
public import JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Combined
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Selection
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Index
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Native
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Original
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Construct
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Core
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Compact
import all JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Combined
import Lean

/-!
Exhaustive actual-origin, exported contract/type and recursive standard-three
axiom audit. Every declaration in each implementation origin is included,
including private and generated declarations. The required API inventory
contains 67 theorem heads, fifteen contract definitions, and the six structure
types with their full constructors. Every required head prints its fully
elaborated type; every contract definition also prints its defining value.
The printer exposes implicit arguments, universes and proof terms and rejects
finite-budget omissions. The original-family producer premises remain explicit;
this audit itself grants no geometric premise or blueprint status change.
-/

open Lean Elab Command

set_option maxHeartbeats 6000000

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Index,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Native,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Original,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Construct,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Core,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.residual_positiveRegularParameters, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.dense_positiveRegularParameters, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_positiveRegularParameter_mem_open, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_positiveRegularParameter_mem_ball, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.identity_state_surjective_joint, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.nonnegativeRegularParameter_of_positive, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.residual_regularParameters, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.dense_regularParameters, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_regularParameter_mem_open, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_regularParameter_mem_ball, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_apply, `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_fixedParameter, `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_geometricDerivative, `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_hasFDerivAt, `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_contDiffAt, `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_surjective_fderiv, `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.geometricExtension_isFredholm, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.geometricExtension_index, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.stateIndex_lowerBound_of_geometric_surjective, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.stateIndex_ge_neg_one_of_neck_surjective, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.not_surjective_neck_of_stateIndex_le_neg_two, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.geometricDerivative_eq_coprod, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.actualGeometricDerivative_isFredholm, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.actualGeometricDerivative_index, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.actualStateIndex_lowerBound, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.differentiableAt_fixedRelativeParameter, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_geometricDerivative_isFredholm, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_geometricDerivative_index, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_stateIndex_ge_neg_one, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_negativeIndex_zeroSet_empty, `JainFirst.Unconditional.RelativeHomotopyRegularity.Index, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.NativeRepresentation.surjective_of_positiveRegularParameter, `JainFirst.Unconditional.RelativeHomotopyRegularity.Native, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.native_identity_surjective, `JainFirst.Unconditional.RelativeHomotopyRegularity.Native, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_nativeRegularParameter_mem_open, `JainFirst.Unconditional.RelativeHomotopyRegularity.Native, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_nativeRegularParameter_mem_ball, `JainFirst.Unconditional.RelativeHomotopyRegularity.Native, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.section_contDiffAt, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.physical_residual, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.zero_of_native, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_identity_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_residual_positive_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_residual_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_exists_regularParameter_mem_ball, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.PositiveRegularParameter, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.NonnegativeRegularParameter, `JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection, `JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.sectionMap, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.physicalMap, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.nativeDomain, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingNativeRegularAt, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingIdentityStateRegular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.NativeRepresentation, `JainFirst.Unconditional.RelativeHomotopyRegularity.Native, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.NativeRepresentation.mk, `JainFirst.Unconditional.RelativeHomotopyRegularity.Native, "constructor"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.mk, `JainFirst.Unconditional.RelativeHomotopyRegularity.Original, "constructor"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingSelectionInputs.residual_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_residual_all_problems, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_exists_commonRegularParameter_mem_open, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_exists_commonRegularParameter_mem_ball, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.AllOriginalMovingProblemsRegular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingProblem, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingProblem.mk, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "constructor"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingSelectionInputs, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingSelectionInputs.mk, `JainFirst.Unconditional.RelativeHomotopyRegularity.Aggregate, "constructor"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_originalMovingChart_of_retainedReadout, `JainFirst.Unconditional.RelativeHomotopyRegularity.Construct, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_originalMovingChart_of_retainedRates, `JainFirst.Unconditional.RelativeHomotopyRegularity.Construct, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.retainedMovingReadout_core_of_native, `JainFirst.Unconditional.RelativeHomotopyRegularity.Core, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.core_of_native_of_retainedReadout, `JainFirst.Unconditional.RelativeHomotopyRegularity.Core, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalMoving_cover_core_of_retainedReadouts, `JainFirst.Unconditional.RelativeHomotopyRegularity.Core, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.section_contDiffAt, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.physical_residual, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.zero_of_native, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalCompact_identity_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalCompact_residual_positive_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalCompact_residual_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalCompact_exists_regularParameter_mem_ball, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.sectionMap, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.physicalMap, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.nativeDomain, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactNativeRegularAt, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactIdentityStateRegular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.mk, `JainFirst.Unconditional.RelativeHomotopyRegularity.Compact, "constructor"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_originalCompactChart_of_retainedReadout, `JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.exists_originalCompactChart_of_fullEndJets, `JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.retainedCompactReadout_core_of_native, `JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.core_of_native_of_retainedReadout, `JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalCompact_cover_core_of_retainedReadouts, `JainFirst.Unconditional.RelativeHomotopyRegularity.CompactConstruct, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactSelectionInputs.residual_regular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalCompact_residual_all_problems, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalRelative_residual_all_problems, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalRelative_exists_commonRegularParameter_mem_open, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.originalRelative_exists_commonRegularParameter_mem_ball, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.AllOriginalCompactProblemsRegular, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactSelectionInputs, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "inductive"),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactSelectionInputs.mk, `JainFirst.Unconditional.RelativeHomotopyRegularity.Combined, "constructor")]
  unless owners.size == 11 && required.size == 94 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 67 do
    throwError "Relative homotopy regularity implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.RelativeHomotopyRegularity.PositiveRegularParameter,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.NonnegativeRegularParameter,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.sectionMap,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.physicalMap,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingChart.nativeDomain,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingNativeRegularAt,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalMovingIdentityStateRegular,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.AllOriginalMovingProblemsRegular,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.sectionMap,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.physicalMap,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactChart.nativeDomain,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactNativeRegularAt,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.OriginalCompactIdentityStateRegular,
    `JainFirst.Unconditional.RelativeHomotopyRegularity.AllOriginalCompactProblemsRegular]
  unless contractDefinitions.size == 15 do
    throwError "Expected exactly fifteen relative homotopy regularity contract definitions"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Contract definition absent from required inventory: {contractName}"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Implementation owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeHomotopyRegularity." then
      unless owners.contains imp.module do
        throwError m!"Imported implementation source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate required-public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required public head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported public head: {name}"
    if isPrivateName name then
      throwError m!"Required-public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required public head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Public head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required public head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required public head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required public head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.all true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
            let opts := opts.setBool `pp.all true
            let opts := opts.set `pp.maxSteps (1000000 : Nat)
            let opts := opts.setBool `pp.deepTerms true
            let opts := opts.setBool `pp.proofs true
            let opts := opts.setBool `pp.funBinderTypes true
            opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
      ).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("module", toJson owner.toString),
        ("name", toJson name.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let row := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_ORIGIN {row.compress}"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_SUMMARY {summary.compress}"
