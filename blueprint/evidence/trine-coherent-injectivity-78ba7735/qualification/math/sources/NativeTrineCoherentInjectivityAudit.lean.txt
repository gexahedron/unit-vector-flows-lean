module

public import JainFirst.Floer.StripFiniteWindowSeparation
import all JainFirst.Floer.StripFiniteWindowSeparation
public import JainFirst.Pairwise.NativeTrineCoherentPhaseEquations
import all JainFirst.Pairwise.NativeTrineCoherentPhaseEquations
public import JainFirst.Pairwise.NativeTrinePhasePositionKernel
import all JainFirst.Pairwise.NativeTrinePhasePositionKernel
public import JainFirst.Pairwise.NativeTrinePhasePosition
import all JainFirst.Pairwise.NativeTrinePhasePosition
public import JainFirst.Pairwise.NativeTrinePhasePositionConvergence
import all JainFirst.Pairwise.NativeTrinePhasePositionConvergence
public import JainFirst.Pairwise.NativeTrineRegionalTranslationAlignment
import all JainFirst.Pairwise.NativeTrineRegionalTranslationAlignment
public import JainFirst.Pairwise.NativeTrineCoherentInjectivity
import all JainFirst.Pairwise.NativeTrineCoherentInjectivity
import Lean

/-! Independent exhaustive actual-origin and exported-API audit for the
coherent local-trine neck-injectivity package. Every declaration originating
in all seven implementation modules, including private and generated
declarations, must have recursive axioms confined to the standard three.
The 26 explicitly required public heads have their actual owners and
declaration kinds checked. Compiler/source/complete-output provenance is
recorded separately; this audit source alone grants no compiler acceptance.
The calibrated readout is a set-theoretic left inverse on the glued image;
this audit does not claim that it supplies a continuous or smooth collar. -/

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
    (`JainFirst.Pairwise.NativeTrineCoherentPhaseEquations, #[
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.shiftedPhysicalMap_compactStripShift, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.shiftedPhysicalMap_eq_of_translation, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.correction_mem_twoPhaseSlice, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.left_physicalPhase_equation, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.right_physicalPhase_equation, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalPhase_equations_of_map_eq, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalPhase_equations_of_translation, "theorem")]),
    (`JainFirst.Pairwise.NativeTrinePhasePositionKernel, #[
      (`JainFirst.Pairwise.TrineAmbient.exists_trineSpatialFixedTestKernel, "theorem")]),
    (`JainFirst.Pairwise.NativeTrinePhasePosition, #[
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.physicalShift, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.physicalShift_apply, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.physicalShift_zero, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.continuous_physicalShift, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.physicalShift_shiftedPhysicalMap, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.isOpen_support_neighbourhood, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.exists_retained_phase_kernel, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.exists_unique_small_physical_shift, "theorem")]),
    (`JainFirst.Pairwise.NativeTrinePhasePositionConvergence, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendsto_shifted_regionalZero_physicalMaps, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_physical_neighbourhoods, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalTranslationAlignment, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_regionalZero_translation_alignment, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentInjectivity, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_physicalMap_neck_injective, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeQuotient_neck_injective, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_uniform_physicalMap_neck_injective, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_recoveredQuotient_neck_injective, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_calibrated_nativeNeck_readout, "theorem")])]

  unless expected.size == 7 do
    throwError "Coherent trine injectivity audit must check seven implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 26 do
    throwError "Coherent trine injectivity audit must check 26 required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 25 do
    throwError "Coherent trine injectivity audit must require 25 public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 1 do
    throwError "Coherent trine injectivity audit must require one public definition"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate coherent trine injectivity implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Coherent trine injectivity owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing coherent trine injectivity implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Coherent trine injectivity owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Coherent trine injectivity owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Coherent trine injectivity actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required coherent trine injectivity declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate coherent trine injectivity public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported coherent trine injectivity public head: {name}"
      if isPrivateName name then
        throwError m!"Required coherent trine injectivity head is private: {name}"
      unless names.contains name do
        throwError m!"Required coherent trine injectivity head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required coherent trine injectivity head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong coherent trine injectivity declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive coherent trine injectivity axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_TRINE_INJECTIVITY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_TRINE_INJECTIVITY_ORIGIN {summary.compress}"
