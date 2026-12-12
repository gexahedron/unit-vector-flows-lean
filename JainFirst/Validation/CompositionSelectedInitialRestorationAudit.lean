module

public import JainFirst.Validation.CompositionActualHeldNativeRows
public import JainFirst.Validation.CompositionBoundedHamiltonian
public import JainFirst.Validation.CompositionFixedPrincipal
public import JainFirst.Validation.CompositionFixedZeroth
public import JainFirst.Validation.CompositionAugmentedCoefficients
public import JainFirst.Validation.CompositionAugmentedWholeJets
public import JainFirst.Validation.CompositionCommonCoefficients
public import JainFirst.Validation.CompositionRestoredRows
public import JainFirst.Validation.CompositionSelectedRestoredRows
public import JainFirst.Validation.CompositionSingleHeldRestoration
public import JainFirst.Validation.CompositionHeldInput
public import JainFirst.Validation.CompositionSelectedInitialRestoration
import all JainFirst.Validation.CompositionActualHeldNativeRows
import all JainFirst.Validation.CompositionBoundedHamiltonian
import all JainFirst.Validation.CompositionFixedPrincipal
import all JainFirst.Validation.CompositionFixedZeroth
import all JainFirst.Validation.CompositionAugmentedCoefficients
import all JainFirst.Validation.CompositionAugmentedWholeJets
import all JainFirst.Validation.CompositionCommonCoefficients
import all JainFirst.Validation.CompositionRestoredRows
import all JainFirst.Validation.CompositionSelectedRestoredRows
import all JainFirst.Validation.CompositionSingleHeldRestoration
import all JainFirst.Validation.CompositionHeldInput
import all JainFirst.Validation.CompositionSelectedInitialRestoration
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import Lean

/-!
Actual-origin audit for the selected moving two-window composition
constructor. Enumerate every declaration in the twelve implementation
origins, including private, local-instance and generated declarations.
Check 65 authored public heads, both generated constructor contracts and
the exact 33 literal guards. The three public input witnesses below are
checked as separate dependencies, not counted as new implementation.
No numerical residual estimate, finiteness theorem, inverse or continuity
of an independently chosen family follows just from this inventory.
-/

open Lean Elab Command

set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.CompositionActualHeldNativeRows,
    `JainFirst.Validation.CompositionBoundedHamiltonian,
    `JainFirst.Validation.CompositionFixedPrincipal,
    `JainFirst.Validation.CompositionFixedZeroth,
    `JainFirst.Validation.CompositionAugmentedCoefficients,
    `JainFirst.Validation.CompositionAugmentedWholeJets,
    `JainFirst.Validation.CompositionCommonCoefficients,
    `JainFirst.Validation.CompositionRestoredRows,
    `JainFirst.Validation.CompositionSelectedRestoredRows,
    `JainFirst.Validation.CompositionSingleHeldRestoration,
    `JainFirst.Validation.CompositionHeldInput,
    `JainFirst.Validation.CompositionSelectedInitialRestoration]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation, `JainFirst.Validation.CompositionActualHeldNativeRows, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_eq, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_spec, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_bound, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.centeredData, `JainFirst.Validation.CompositionActualHeldNativeRows, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.RawLaws, `JainFirst.Validation.CompositionActualHeldNativeRows, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.RawLaws.mk, `JainFirst.Validation.CompositionActualHeldNativeRows, "constructor"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.centered_raw_laws, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.exists_centered_raw_family, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.HeldCut, `JainFirst.Validation.CompositionActualHeldNativeRows, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_exterior, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_buffer, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_compact, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_neck_close, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_jet, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_moving_cut_inputs, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_moving_rawPhysicalJets, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Private.OriginalCompositionHeldBothRails.eventually_heldComposition_both_original_rails, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Private.OriginalCompositionV253BothRails.heldCut_both_hPre_rails_and_full_original_branedata, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.chartPreglue_nativeResidual_exterior, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_physical_nativeResidual_exterior, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_literal_pair_whole_jets_and_native_rows, `JainFirst.Validation.CompositionActualHeldNativeRows, "theorem"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.compositionHChannels, `JainFirst.Validation.CompositionBoundedHamiltonian, "definition"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.exists_compact_compositionHChannels, `JainFirst.Validation.CompositionBoundedHamiltonian, "theorem"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.boundedHamiltonian, `JainFirst.Validation.CompositionBoundedHamiltonian, "definition"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.boundedHamiltonian_eq_translatedData, `JainFirst.Validation.CompositionBoundedHamiltonian, "theorem"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.contMDiff_boundedHamiltonian, `JainFirst.Validation.CompositionBoundedHamiltonian, "theorem"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.boundedAmbientHamiltonianVector, `JainFirst.Validation.CompositionBoundedHamiltonian, "definition"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.contDiffOn_boundedAmbientHamiltonianVector, `JainFirst.Validation.CompositionBoundedHamiltonian, "theorem"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.pushFixedReadout, `JainFirst.Validation.CompositionBoundedHamiltonian, "definition"),
    (`JainFirst.Validation.CompositionBoundedHamiltonian.exists_fixedFullHamiltonianVector_readout, `JainFirst.Validation.CompositionBoundedHamiltonian, "theorem"),
    (`JainFirst.Validation.CompositionFixedPrincipal.principalPhysicalReadout, `JainFirst.Validation.CompositionFixedPrincipal, "definition"),
    (`JainFirst.Validation.CompositionFixedPrincipal.contDiff_principalPhysicalReadout, `JainFirst.Validation.CompositionFixedPrincipal, "theorem"),
    (`JainFirst.Validation.CompositionFixedPrincipal.fixedAnchorPrincipal, `JainFirst.Validation.CompositionFixedPrincipal, "definition"),
    (`JainFirst.Validation.CompositionFixedPrincipal.contDiffOn_fixedAnchorPrincipal, `JainFirst.Validation.CompositionFixedPrincipal, "theorem"),
    (`JainFirst.Validation.CompositionFixedPrincipal.fixedAnchorPrincipal_matches_original, `JainFirst.Validation.CompositionFixedPrincipal, "theorem"),
    (`JainFirst.Validation.CompositionFixedZeroth.roundTripFeature, `JainFirst.Validation.CompositionFixedZeroth, "definition"),
    (`JainFirst.Validation.CompositionFixedZeroth.contDiffOn_roundTripFeature, `JainFirst.Validation.CompositionFixedZeroth, "theorem"),
    (`JainFirst.Validation.CompositionFixedZeroth.zerothAmbientStructure, `JainFirst.Validation.CompositionFixedZeroth, "definition"),
    (`JainFirst.Validation.CompositionFixedZeroth.zerothAmbientForce, `JainFirst.Validation.CompositionFixedZeroth, "definition"),
    (`JainFirst.Validation.CompositionFixedZeroth.fixedAnchorZeroth, `JainFirst.Validation.CompositionFixedZeroth, "definition"),
    (`JainFirst.Validation.CompositionFixedZeroth.contDiffOn_fixedAnchorZeroth, `JainFirst.Validation.CompositionFixedZeroth, "theorem"),
    (`JainFirst.Validation.CompositionFixedZeroth.fixedAnchorZeroth_matches_original, `JainFirst.Validation.CompositionFixedZeroth, "theorem"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.augmentedReadout, `JainFirst.Validation.CompositionAugmentedCoefficients, "definition"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.projectJet, `JainFirst.Validation.CompositionAugmentedCoefficients, "definition"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.augmentedPrincipal, `JainFirst.Validation.CompositionAugmentedCoefficients, "definition"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.augmentedZeroth, `JainFirst.Validation.CompositionAugmentedCoefficients, "definition"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.contDiff_augmentedReadout, `JainFirst.Validation.CompositionAugmentedCoefficients, "theorem"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.vertical_augmentedReadout, `JainFirst.Validation.CompositionAugmentedCoefficients, "theorem"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.contDiffOn_augmentedCoefficients, `JainFirst.Validation.CompositionAugmentedCoefficients, "theorem"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.augmentedFeatureAt, `JainFirst.Validation.CompositionAugmentedCoefficients, "definition"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.projectJet_augmentedFeatureAt, `JainFirst.Validation.CompositionAugmentedCoefficients, "theorem"),
    (`JainFirst.Validation.CompositionAugmentedCoefficients.augmentedCoefficients_match_original, `JainFirst.Validation.CompositionAugmentedCoefficients, "theorem"),
    (`JainFirst.Validation.CompositionAugmentedWholeJets.pushedClockFromChannels, `JainFirst.Validation.CompositionAugmentedWholeJets, "definition"),
    (`JainFirst.Validation.CompositionAugmentedWholeJets.actualSpliceBase, `JainFirst.Validation.CompositionAugmentedWholeJets, "definition"),
    (`JainFirst.Validation.CompositionAugmentedWholeJets.actualSpliceBase_eq_frame, `JainFirst.Validation.CompositionAugmentedWholeJets, "theorem"),
    (`JainFirst.Validation.CompositionAugmentedWholeJets.exists_actualSplice_compactAugmentedJet, `JainFirst.Validation.CompositionAugmentedWholeJets, "theorem"),
    (`JainFirst.Validation.CompositionCommonCoefficients.exists_fixedCompositionCoefficients_sameCarrier, `JainFirst.Validation.CompositionCommonCoefficients, "theorem"),
    (`JainFirst.Validation.CompositionRestoredRows.CompositionReadoutWitness, `JainFirst.Validation.CompositionRestoredRows, "inductive"),
    (`JainFirst.Validation.CompositionRestoredRows.CompositionReadoutWitness.mk, `JainFirst.Validation.CompositionRestoredRows, "constructor"),
    (`JainFirst.Validation.CompositionRestoredRows.CompositionReadoutWitness.wholeFibre_eq, `JainFirst.Validation.CompositionRestoredRows, "theorem"),
    (`JainFirst.Validation.CompositionRestoredRows.gaugeBraneAt, `JainFirst.Validation.CompositionRestoredRows, "definition"),
    (`JainFirst.Validation.CompositionRestoredRows.exists_originalComposition_sameCarrier_framedSections, `JainFirst.Validation.CompositionRestoredRows, "theorem"),
    (`JainFirst.Private.OriginalCompositionSelectedAdmissionRetention.exists_selectedComposition_actualBranes_framedSections_retaining_admission_receipts, `JainFirst.Validation.CompositionSelectedRestoredRows, "theorem"),
    (`JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_literal_pair_single_restoration, `JainFirst.Validation.CompositionSingleHeldRestoration, "theorem"),
    (`JainFirst.Validation.CompositionHeldInput.exists_selectedComposition_originalChart_andPreglue, `JainFirst.Validation.CompositionHeldInput, "theorem"),
    (`JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_selected_chart_three_regions_and_single_restoration, `JainFirst.Validation.CompositionSelectedInitialRestoration, "theorem")]
  let guardedHeads : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_eq,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_spec,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.rawRotation_bound,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.centered_raw_laws,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.exists_centered_raw_family,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_exterior,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_buffer,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_compact,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_neck_close,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_jet,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_moving_cut_inputs,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_moving_rawPhysicalJets,
    `JainFirst.Private.OriginalCompositionHeldBothRails.eventually_heldComposition_both_original_rails,
    `JainFirst.Private.OriginalCompositionV253BothRails.heldCut_both_hPre_rails_and_full_original_branedata,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.chartPreglue_nativeResidual_exterior,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition.held_physical_nativeResidual_exterior,
    `JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_literal_pair_whole_jets_and_native_rows,
    `JainFirst.Validation.CompositionBoundedHamiltonian.exists_compact_compositionHChannels,
    `JainFirst.Validation.CompositionBoundedHamiltonian.exists_fixedFullHamiltonianVector_readout,
    `JainFirst.Validation.CompositionFixedPrincipal.fixedAnchorPrincipal_matches_original,
    `JainFirst.Validation.CompositionFixedPrincipal.contDiffOn_fixedAnchorPrincipal,
    `JainFirst.Validation.CompositionFixedZeroth.fixedAnchorZeroth_matches_original,
    `JainFirst.Validation.CompositionFixedZeroth.contDiffOn_fixedAnchorZeroth,
    `JainFirst.Validation.CompositionAugmentedCoefficients.augmentedCoefficients_match_original,
    `JainFirst.Validation.CompositionAugmentedCoefficients.contDiffOn_augmentedCoefficients,
    `JainFirst.Validation.CompositionAugmentedWholeJets.exists_actualSplice_compactAugmentedJet,
    `JainFirst.Validation.CompositionCommonCoefficients.exists_fixedCompositionCoefficients_sameCarrier,
    `JainFirst.Validation.CompositionRestoredRows.exists_originalComposition_sameCarrier_framedSections,
    `JainFirst.Validation.CompositionRestoredRows.CompositionReadoutWitness.wholeFibre_eq,
    `JainFirst.Private.OriginalCompositionSelectedAdmissionRetention.exists_selectedComposition_actualBranes_framedSections_retaining_admission_receipts,
    `JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_literal_pair_single_restoration,
    `JainFirst.Validation.CompositionHeldInput.exists_selectedComposition_originalChart_andPreglue,
    `JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_selected_chart_three_regions_and_single_restoration]
  let terminal : Name := `JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_selected_chart_three_regions_and_single_restoration
  let terminalOwner : Name := `JainFirst.Validation.CompositionSelectedInitialRestoration
  unless owners.size == 12 && required.size == 67 &&
      guardedHeads.size == 33 do
    throwError "Selected natural composition frame inventory changed"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 42 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 21 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 2 &&
      (required.filter (fun row ↦ row.2.2 == "constructor")).size == 2 do
    throwError "Selected natural composition frame public-head kinds changed"
  unless guardedHeads.contains terminal &&
      required.contains (terminal, terminalOwner, "theorem") do
    throwError "The guarded original moving composition theorem is absent"
  let mut seenGuardedHeads : Array Name := #[]
  for name in guardedHeads do
    if seenGuardedHeads.contains name then
      throwError m!"Duplicate selected natural composition frames guarded head: {name}"
    seenGuardedHeads := seenGuardedHeads.push name
    unless required.any (fun row ↦ row.1 == name && row.2.2 == "theorem") do
      throwError m!"Selected natural composition frames literal guard does not refer to a required theorem: {name}"
  let contractBodies := (required.filter (fun row ↦ row.2.2 == "definition")).map Prod.fst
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
      throwError m!"Duplicate selected natural composition frames implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing selected natural composition frames implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Selected natural composition frames owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Selected natural composition frames owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Selected natural composition frames owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Validation.Composition" then
      unless owners.contains imp.module do
        throwError m!"Imported selected natural composition frames source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate selected natural composition frames required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required selected natural composition frames head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported selected natural composition frames public head: {name}"
    if isPrivateName name then
      throwError m!"Required selected natural composition frames public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required selected natural composition frames head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required selected natural composition frames head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required selected natural composition frames head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required selected natural composition frames head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required selected natural composition frames head has an open elaborated type: {name}"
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
        throwError m!"Incomplete selected natural composition frames public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"COMPOSITION_SELECTED_NATURAL_PUBLIC {row.compress}"
      if contractBodies.contains name then
        let body ← match info with
          | .defnInfo declaration => pure declaration.value
          | _ => throwError m!"Selected natural composition frame definition is missing: {name}"
        if body.hasMVar || body.hasFVar || body.hasLooseBVars then
          throwError m!"Selected natural composition frames contract head has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr body).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete selected natural composition frames contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("body_kind", toJson "definition"),
          ("body_fingerprint", toJson ((hash body).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"COMPOSITION_SELECTED_NATURAL_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Independent anchors: the output retained by the terminal theorem
  -- has the original weighted offset, completed spaces, branes and rails.
  let inputs : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients.mk, `JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces, "constructor"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.mk, `JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces, "constructor"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.sectionMap_zero_ae, `JainFirst.Unconditional.ContinuationBreakingFrames.Restored, "theorem")]
  for (name, owner, expectedKind) in inputs do
    if owners.contains owner || seenRequired.contains name then
      throwError m!"Input contract counted inside the implementation: {name}"
    unless publicEnv.contains name do
      throwError m!"Missing public original frame contract: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"No origin for original frame contract: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Wrong origin for original frame contract: {name}"
    let info := (fullEnv.find? name).get!
    unless kindOf info == expectedKind do
      throwError m!"Wrong kind for original frame contract: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Open type for original frame contract: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected original frame input axiom in {name}: {axiomName}"
    let renderedType ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (1000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr info.type).pretty (width := 1000000)
    if renderedType.contains '⋯' then
      throwError m!"Incomplete original frame contract: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("kind", toJson expectedKind),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPOSITION_SELECTED_NATURAL_INPUT {row.compress}"
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Selected natural composition frames actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Selected natural composition frames actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      if guardedHeads.contains name then
        unless axioms.size == allowed.size && allowed.all (fun axiomName ↦ axioms.contains axiomName) do
          throwError m!"Selected natural composition frames literal Std3 guard mismatch in {name}"
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive selected natural composition frames axiom in {name}: {axiomName}"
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
      logInfo m!"COMPOSITION_SELECTED_NATURAL_AXIOMS {row.compress}"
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
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPOSITION_SELECTED_NATURAL_ORIGIN {summary.compress}"
  for name in seenRequired do
    unless allNames.contains name do
      throwError m!"Required declaration escaped actual-origin traversal: {name}"
  unless observedAxioms.size == allowed.size &&
      allowed.all (fun axiomName ↦ observedAxioms.contains axiomName) do
    throwError "Unexpected total recursive axiom union"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("literal_guard_heads", toJson guardedHeads.size),
    ("expanded_contract_bodies", toJson contractBodies.size),
    ("expanded_definition_bodies", toJson contractBodies.size),
    ("input_contracts", toJson inputs.size),
    ("terminal", toJson terminal.toString),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPOSITION_SELECTED_NATURAL_TOTAL {summary.compress}"
