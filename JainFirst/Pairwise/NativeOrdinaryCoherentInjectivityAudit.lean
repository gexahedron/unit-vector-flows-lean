module

public import JainFirst.Floer.StripFiniteWindowSeparation
import all JainFirst.Floer.StripFiniteWindowSeparation
public import JainFirst.Pairwise.NativeOrdinaryCoherentPhaseEquations
import all JainFirst.Pairwise.NativeOrdinaryCoherentPhaseEquations
public import JainFirst.Pairwise.NativeOrdinaryPhasePositionPoint
import all JainFirst.Pairwise.NativeOrdinaryPhasePositionPoint
public import JainFirst.Pairwise.NativeOrdinaryPhasePositionKernel
import all JainFirst.Pairwise.NativeOrdinaryPhasePositionKernel
public import JainFirst.Pairwise.NativeOrdinaryPhasePosition
import all JainFirst.Pairwise.NativeOrdinaryPhasePosition
public import JainFirst.Pairwise.NativeOrdinaryPhasePositionConvergence
import all JainFirst.Pairwise.NativeOrdinaryPhasePositionConvergence
public import JainFirst.Pairwise.NativeOrdinaryTranslationAlignment
import all JainFirst.Pairwise.NativeOrdinaryTranslationAlignment
public import JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity
import all JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity
public import JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityFamily
import all JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityFamily
public import JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityApplication
import all JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityApplication
import Lean

/-! Exhaustive actual-origin and exported-API audit for ordinary neck injectivity.
All declarations of the ten implementation origins, including the unchanged
finite-window prerequisite and the actual coherent-family application, are
checked recursively against the standard three axioms. The 35 required public
heads comprise 32 theorems and three definitions. The application derives
slice membership from the producer's literal inverse ranges, with the original
source threshold, phase family and corrections fixed. This audit grants no
automatic blueprint status or continuity of the set-theoretic neck readout. -/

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
    (`JainFirst.Floer.StripFiniteWindowSeparation, #[
      (`JainFirst.Floer.Strip.exists_finiteWindow_self_shift_separation, "theorem"),
      (`JainFirst.Floer.Strip.exists_finiteWindow_translation_small, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentPhaseEquations, #[
      (`JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity.shiftedPhysicalMap_compactStripShift, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.HasPhysicalSlices, "definition"),
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.hasPhysicalSlices_of_inverse_range, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.physicalPhase_equations, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.physicalPhase_equations_of_translation, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.HasPhysicalSlices, "definition")]),
    (`JainFirst.Pairwise.NativeOrdinaryPhasePositionPoint, #[
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.ordinarySpatialPointPhase_realization, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryPhasePositionKernel, #[
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.exists_ordinarySpatialAveragedKernel, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.exists_ordinarySpatialFixedTestKernel, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryPhasePosition, #[
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.physicalShift, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.physicalShift_apply, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.physicalShift_zero, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.continuous_physicalShift, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.physicalShift_shiftedPhysicalMap, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.isOpen_test_neighbourhood, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.exists_original_test_kernel, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhasePosition.exists_original_test_unique_small_shift, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.exists_left_unique_small_physical_shift, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.exists_right_unique_small_physical_shift, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryPhasePositionConvergence, #[
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.tendsto_shifted_native_physicalMaps, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_native_physical_neighbourhoods, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryTranslationAlignment, #[
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_native_outer_displacement, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.exists_native_translation_alignment, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity, #[
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.exists_physicalMap_neck_injective_of_physicalSlices, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.exists_nativeQuotient_neck_injective_of_physicalSlices, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityFamily, #[
      (`JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_uniform_physicalMap_neck_injective_of_physicalSlices, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.hasPhysicalSlices_of_inverse_range, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_recoveredQuotient_neck_injective_of_physicalSlices, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_recoveredQuotient_neck_injective_of_originalLocalPacket, "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_calibrated_nativeNeck_readout_of_physicalSlices, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityApplication, #[
      (`JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.hasPhysicalSlices, "theorem"),
      (`JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.exists_recoveredQuotient_neck_injective, "theorem"),
      (`JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily.exists_recoveredQuotient_neck_injective_above, "theorem")])]

  unless expected.size == 10 do
    throwError "Ordinary injectivity audit must check ten implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 35 do
    throwError "Ordinary injectivity audit must check 35 required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 32 do
    throwError "Ordinary injectivity audit must require 32 public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 3 do
    throwError "Ordinary injectivity audit must require three public definitions"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut allNames : Array Name := #[]
  let mut allAxioms : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary injectivity implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Ordinary injectivity owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary injectivity implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary injectivity owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary injectivity owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Ordinary injectivity actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required ordinary injectivity declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate ordinary injectivity public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported ordinary injectivity public head: {name}"
      if isPrivateName name then
        throwError m!"Required ordinary injectivity head is private: {name}"
      unless names.contains name do
        throwError m!"Required ordinary injectivity head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required ordinary injectivity head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong ordinary injectivity declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Ordinary injectivity actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary injectivity axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
        unless allAxioms.contains axiomName do
          allAxioms := allAxioms.push axiomName
      let requiredKind := (required.find? (fun requirement ↦ requirement.1 == name)).map Prod.snd
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf (fullEnv.find? name).get!)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson requiredKind.isSome),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_ORDINARY_INJECTIVITY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_ORDINARY_INJECTIVITY_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson expected.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("required_public", toJson seenRequired.size),
    ("required_theorems", toJson (expected.foldl (fun (n : Nat) entry ↦ n +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0)),
    ("required_definitions", toJson (expected.foldl (fun (n : Nat) entry ↦ n +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0)),
    ("distinct_axioms", toJson ((allAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_ORDINARY_INJECTIVITY_TOTAL {summary.compress}"
