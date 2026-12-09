module

public import JainFirst.Unconditional.ContinuationCoherentClass.Choices
public import JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck
public import JainFirst.Unconditional.ContinuationCoherentClass.Compact
public import JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClass
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClocks
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeDisplacement
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClass
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClocks
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveDisplacement
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPreglue
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts
public import JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery
public import JainFirst.Unconditional.ContinuationCoherentClass.Paper
public import JainFirst.Unconditional.ContinuationCoherentClass.Regional
import all JainFirst.Unconditional.ContinuationCoherentClass.Choices
import all JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck
import all JainFirst.Unconditional.ContinuationCoherentClass.Compact
import all JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClass
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClocks
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeDisplacement
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClass
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClocks
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveDisplacement
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingPreglue
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional
import all JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts
import all JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery
import all JainFirst.Unconditional.ContinuationCoherentClass.Paper
import all JainFirst.Unconditional.ContinuationCoherentClass.Regional
import Lean

set_option maxHeartbeats 4200000

/-! Exhaustive actual-origin, complete-public-type, contract-definition and
recursive Std3 audit. Every implementation origin, including private and
generated declarations, is inspected; all exported theorem and contract
heads must have their exact source-declared kind and original owner. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationCoherentClass.Choices,
    `JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck,
    `JainFirst.Unconditional.ContinuationCoherentClass.Compact,
    `JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClass,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClocks,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeDisplacement,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClass,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClocks,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveDisplacement,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingPreglue,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts,
    `JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery,
    `JainFirst.Unconditional.ContinuationCoherentClass.Paper,
    `JainFirst.Unconditional.ContinuationCoherentClass.Regional]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.mk, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.input, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.middle, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.output, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.continuation, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.autonomous, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.mk, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.output, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.middle, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.input, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.continuation, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.autonomous, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.CompactBreakingChoice, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.CompactBreakingClassAt, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.CompactClassAddition.choice_tail, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.MovingBreakingChoice, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.MovingBreakingClassAt, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.MovingClassAddition.choice_tail, `JainFirst.Unconditional.ContinuationCoherentClass.Choices, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PaperBreakingChoice, `JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PaperBreakingClassAt, `JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.paperBreakingChoice_tail, `JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.finite_paper_breakings_common_neck, `JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.retained_finite_paper_breakings_common_neck, `JainFirst.Unconditional.ContinuationCoherentClass.CommonNeck, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.Compact, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.Compact, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.negativeClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.positiveClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeClassAddition.native_class_add, `JainFirst.Unconditional.ContinuationCoherentClass.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveClassAddition.native_class_add, `JainFirst.Unconditional.ContinuationCoherentClass.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.exists_compact_label_retracts, `JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.CompactClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.compactClassAddition_of_nondegenerateEnd, `JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.MovingClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.selectedMovingClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.SelectedMovingInstalledBreakingClassAt, `JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.selectedMovingInstalledBreakingClassAt, `JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.selectedMovingInstalledChoice_tail, `JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.polygonClass_labelCast_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.installedMovingCoefficientClass_add_of_original_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingInstalled, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_signedClass_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClass, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_close_literalSew, `JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_negativeMovingPreglue_splice_close_chord, `JainFirst.Unconditional.ContinuationCoherentClass.MovingNegativeDisplacement, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_signedClass_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClass, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_close_literalSew, `JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_splice_close_chord, `JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveDisplacement, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_selectedMoving_negativePreglue_class_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingPreglue, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.eventually_selectedMoving_positivePreglue_class_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingPreglue, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeMovingClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveMovingClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.negativeMovingClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.positiveMovingClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.NegativeMovingClassAddition.native_class_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PositiveMovingClassAddition.native_class_add, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRegional, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.movingCoefficientEmbedding, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.movingCoefficientEmbedding_apply, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.movingCoefficientEmbedding_range, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.isClosed_movingCoefficientUpper, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.nonempty_movingCoefficientRetracts, `JainFirst.Unconditional.ContinuationCoherentClass.MovingRetracts, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.RecoveryEquation, `JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.CompactBreakingClassAt.negative_nativeRecovery, `JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.CompactBreakingClassAt.positive_nativeRecovery, `JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.MovingBreakingClassAt.negative_nativeRecovery, `JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.MovingBreakingClassAt.positive_nativeRecovery, `JainFirst.Unconditional.ContinuationCoherentClass.NativeRecovery, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.PaperClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.paperClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.retainedPaperClassAddition, `JainFirst.Unconditional.ContinuationCoherentClass.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.framed_regional_signedClass_eq_centre, `JainFirst.Unconditional.ContinuationCoherentClass.Regional, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.negative_regional_signedClass_eq_preglue, `JainFirst.Unconditional.ContinuationCoherentClass.Regional, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentClass.positive_regional_signedClass_eq_preglue, `JainFirst.Unconditional.ContinuationCoherentClass.Regional, "theorem")]
  unless owners.size == 19 && required.size == 71 do
    throwError "Continuation coherent-class implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.input,
    `JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.middle,
    `JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.output,
    `JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.continuation,
    `JainFirst.Unconditional.ContinuationCoherentClass.NegativeBreakingChoice.autonomous,
    `JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.output,
    `JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.middle,
    `JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.input,
    `JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.continuation,
    `JainFirst.Unconditional.ContinuationCoherentClass.PositiveBreakingChoice.autonomous,
    `JainFirst.Unconditional.ContinuationCoherentClass.CompactBreakingChoice,
    `JainFirst.Unconditional.ContinuationCoherentClass.CompactBreakingClassAt,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingBreakingChoice,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingBreakingClassAt,
    `JainFirst.Unconditional.ContinuationCoherentClass.PaperBreakingChoice,
    `JainFirst.Unconditional.ContinuationCoherentClass.PaperBreakingClassAt,
    `JainFirst.Unconditional.ContinuationCoherentClass.NegativeClassAddition,
    `JainFirst.Unconditional.ContinuationCoherentClass.PositiveClassAddition,
    `JainFirst.Unconditional.ContinuationCoherentClass.CompactClassAddition,
    `JainFirst.Unconditional.ContinuationCoherentClass.MovingClassAddition,
    `JainFirst.Unconditional.ContinuationCoherentClass.SelectedMovingInstalledBreakingClassAt,
    `JainFirst.Unconditional.ContinuationCoherentClass.NegativeMovingClassAddition,
    `JainFirst.Unconditional.ContinuationCoherentClass.PositiveMovingClassAddition,
    `JainFirst.Unconditional.ContinuationCoherentClass.movingCoefficientEmbedding,
    `JainFirst.Unconditional.ContinuationCoherentClass.RecoveryEquation,
    `JainFirst.Unconditional.ContinuationCoherentClass.PaperClassAddition]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation coherent-class contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-coherent-class implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-coherent-class implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-coherent-class owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-coherent-class owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-coherent-class owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationCoherentClass." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-coherent-class source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-coherent-class required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-coherent-class head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-coherent-class public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-coherent-class public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-coherent-class head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-coherent-class head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-coherent-class head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-coherent-class head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-coherent-class head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete continuation-coherent-class public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_COHERENT_CLASS_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation coherent-class contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation coherent-class contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation coherent-class contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_COHERENT_CLASS_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Continuation-coherent-class actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-coherent-class actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-coherent-class axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_COHERENT_CLASS_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_COHERENT_CLASS_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_COHERENT_CLASS_TOTAL {summary.compress}"
