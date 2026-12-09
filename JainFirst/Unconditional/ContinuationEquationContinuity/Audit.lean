module

public import JainFirst.Unconditional.ContinuationEquationContinuity.PreglueCompactification
public import JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJoint
public import JainFirst.Unconditional.ContinuationEquationContinuity.Preglue
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesCanonical
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesActual
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesSections
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjectionProfiles
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationOffset
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationModel
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationContinuity
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationRepresentative
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationCoefficientOffset
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeReaders
public import JainFirst.Unconditional.ContinuationEquationContinuity.OffsetSupport
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationRetainedOffset
public import JainFirst.Unconditional.ContinuationEquationContinuity.NativeTube
import all JainFirst.Unconditional.ContinuationEquationContinuity.PreglueCompactification
import all JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJoint
import all JainFirst.Unconditional.ContinuationEquationContinuity.Preglue
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesCanonical
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesActual
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesSections
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection
import all JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjectionProfiles
import all JainFirst.Unconditional.ContinuationEquationContinuity.EquationOffset
import all JainFirst.Unconditional.ContinuationEquationContinuity.EquationModel
import all JainFirst.Unconditional.ContinuationEquationContinuity.EquationContinuity
import all JainFirst.Unconditional.ContinuationEquationContinuity.EquationRepresentative
import all JainFirst.Unconditional.ContinuationEquationContinuity.EquationCoefficientOffset
import all JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeReaders
import all JainFirst.Unconditional.ContinuationEquationContinuity.OffsetSupport
import all JainFirst.Unconditional.ContinuationEquationContinuity.EquationRetainedOffset
import all JainFirst.Unconditional.ContinuationEquationContinuity.NativeTube
import Lean

/-! Exhaustive actual-origin audit, including private and generated declarations.
Only the three standard recursive axioms are permitted. These source checks
do not establish the remaining geometric attachment or action acceptance. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationEquationContinuity.PreglueCompactification, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_parametric_compactifyStrip, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJoint, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_chartPreglue_varying, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.Preglue, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_straight, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_negativeFormula, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_negativeBreakingPreglue, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_positiveFormula, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_positiveBreakingPreglue, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.FullFibreReadoutNatural, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.ambientTube_eq_of_displacement_eq, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.fullFibreReadoutNatural_retracted, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.FullFibreReadoutNatural.change_frame, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_uniformCompactNativeTube_natural, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_splice_align, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_splice_matrixFun, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_splice_transport, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_neckSpliceData_U, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_neckTransport_matrix, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_neckTransport_backShift, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_splicedConst, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_splicedMatrix, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_splicedLeftAlign, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_splicedRightAlign, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesCanonical, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.NegativeSplicedFormula, "inductive"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_negativeSplicedFormula, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.PositiveSplicedFormula, "inductive"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_positiveSplicedFormula, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesActual, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_straightC_of_continuous, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.NegativeSplicedFormula.continuous_matrix, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.NegativeSplicedFormula.continuous_matrixMap, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.NegativeSplicedFormula.continuous_leftAlign, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.NegativeSplicedFormula.continuous_rightAlign, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.PositiveSplicedFormula.continuous_matrix, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.PositiveSplicedFormula.continuous_matrixMap, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.PositiveSplicedFormula.continuous_leftAlign, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.PositiveSplicedFormula.continuous_rightAlign, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.backgroundClamp, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_backgroundClamp, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.backgroundClamp_mem, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.backgroundClamp_eq, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.featureJet, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_canonicalJetBackground, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.canonicalJetBackground, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.canonicalJetBackground_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.canonicalJetBackground_mem, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.canonicalJetBackground_closedStrip, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.canonicalJetBackground_independent, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.canonicalJetBackground_norm_sub_le, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.tendsto_canonicalJetBackground, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesSections, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_uniformFramedSections_natural, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_uniformTraceRetraction, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_uniformTraceProjectorReadout, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjectionProfiles, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.edgeFeatureJet_mem, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.boundedEdgeJetReadout, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.boundedEdgeJetReadout_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_boundedEdgeJetReadout, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.longitudinalJetReadout, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_longitudinalJetReadout, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.edgeReadoutProfile, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.edgeReadoutDerivativeProfile, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.edgeReadoutProfile_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.edgeReadoutProfile_eq_function, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.contDiff_edgeReadoutProfile, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.edgeReadoutDerivativeProfile_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.projectorWidth, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.sourceGaugeFromFeatureJets, "definition")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.EquationOffset, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.memLp_compactOffsetWeight, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.compactOffsetWeight, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.compactOffsetWeight_ae, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.compactOffsetMap, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.compactOffsetMap_ae, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.compactOffsetMap_ae_of_support, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.compactOffsetMap_eq_offset, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_offset_of_compact_support, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.EquationModel, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationValueReader, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationRawReader, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationDsReader, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationDtReader, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationD0Reader, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationParameter, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.pulledSection, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.pulledSection_zero, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationReaders_ae, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationParameter_mem_domain, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.pulledSection_eq_banach, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_equationParameter, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.EquationContinuity, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.UniformStateC1OnClosedBall, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.UniformStateC1OnClosedBall.continuousOn_zero, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.UniformStateC1OnClosedBall.continuousOn_fderiv_zero, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_local_region_ball, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_uniformC1_pulledSection, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.EquationRepresentative, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationParameterWithBackground, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationParameterWithBackground_mem_domain, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.pulledSection_eq_banach_withBackground, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_equationParameterWithBackground, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.exists_uniformC1_pulledSection_withBackground, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.EquationCoefficientOffset, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.centreCoefficient, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.centreCoefficient_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_centreCoefficient, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_coefficientOffset, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeReaders, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.sourceValueClamp, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.fullBoundedValue_sourceValueClamp, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.sourceGaugeValueField, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_sourceGaugeValueField, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.sourceGaugeValueReader, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_sourceGaugeValueReader, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.sourceGaugeValueReader_eq, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_actualSourceGaugeValues, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_actualSourceGaugeRaw, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.OffsetSupport, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.localSpliceSupport, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.isCompact_localSpliceSupport, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.negative_off_localSpliceSupport, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.positive_off_localSpliceSupport, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.centreCoefficient_eq_framedResidual, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.negative_centreCoefficient_support, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.positive_centreCoefficient_support, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.EquationRetainedOffset, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationJetBackground, "definition"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationJetBackground_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationJetBackground_closedStrip, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationJetBackground_mem_domain, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.equationJetBackground_eq_canonical, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_equationJetBackground_of_uniformJets, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuousOn_retainedOffset, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_negativeRetainedOffset, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_positiveRetainedOffset, "theorem")]),
    (`JainFirst.Unconditional.ContinuationEquationContinuity.NativeTube, #[
      (`JainFirst.Unconditional.ContinuationEquationContinuity.readout_compactTube, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.readout_nativeMap, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.dist_compactValues_le_dist_fullValues, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_familyCompactValues, "theorem"),
      (`JainFirst.Unconditional.ContinuationEquationContinuity.continuous_familyNativeMap, "theorem")])]
  unless scopes.size == 20 do
    throwError "Unexpected implementation origin count"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationEquationContinuity." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation equation continuity source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated continuation equation continuity origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation equation continuity implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation equation continuity origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation equation continuity origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty continuation equation continuity actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated continuation equation continuity required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported continuation equation continuity public head: {name}"
      if isPrivateName name then
        throwError m!"Required continuation equation continuity head is private: {name}"
      unless names.contains name do
        throwError m!"Required continuation equation continuity head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing continuation equation continuity declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation equation continuity head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty
      if renderedType.contains '⋯' then
        throwError m!"Incomplete continuation equation continuity public type rendering: {name}"
      let publicRow := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_EQUATION_PUBLIC {publicRow.compress}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating continuation equation continuity declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation equation continuity axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_EQUATION_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_EQUATION_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 129 do
    throwError "Unexpected required public head count"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_EQUATION_SUMMARY {summary.compress}"
