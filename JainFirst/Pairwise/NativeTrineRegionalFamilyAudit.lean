module

public import JainFirst.Pairwise.NativeTrineRegionalZeroData
import all JainFirst.Pairwise.NativeTrineRegionalZeroData
public import JainFirst.Pairwise.NativeTrineRegionalZeroSmooth
import all JainFirst.Pairwise.NativeTrineRegionalZeroSmooth
public import JainFirst.Pairwise.NativeTrineRegionalZeroEnergy
import all JainFirst.Pairwise.NativeTrineRegionalZeroEnergy
public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
import all JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
public import JainFirst.Pairwise.NativeTrineRegionalZeroNewton
import all JainFirst.Pairwise.NativeTrineRegionalZeroNewton
public import JainFirst.Pairwise.NativeTrineRegionalFamilyValues
import all JainFirst.Pairwise.NativeTrineRegionalFamilyValues
public import JainFirst.Pairwise.NativeTrineRegionalFamilyJets
import all JainFirst.Pairwise.NativeTrineRegionalFamilyJets
public import JainFirst.Pairwise.NativeTrineRegionalFamilyUniform
import all JainFirst.Pairwise.NativeTrineRegionalFamilyUniform
public import JainFirst.Pairwise.NativeTrineRegionalFamilyNonstationary
import all JainFirst.Pairwise.NativeTrineRegionalFamilyNonstationary
public import JainFirst.Pairwise.NativeTrineRegionalFamilyEnergy
import all JainFirst.Pairwise.NativeTrineRegionalFamilyEnergy
public import JainFirst.Pairwise.NativeTrineRegionalFamilyFinite
import all JainFirst.Pairwise.NativeTrineRegionalFamilyFinite
import Lean

/-! Independent exhaustive actual-origin and exported-API audit for the
regional local-trine zero and family package. Every declaration originating
in all eleven implementation modules, including private and generated
declarations, must have recursive axioms confined to the standard three.
The 42 explicitly required public heads have their actual owners and
declaration kinds checked. Compiler/source/complete-output provenance is
recorded separately; this audit source alone grants no compiler acceptance. -/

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
    (`JainFirst.Pairwise.NativeTrineRegionalZeroData, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData, "inductive"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingCorrectionData.toRegionalZero, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.physicalMap, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingCorrectionData.toRegionalZero_physicalMap, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.weak_equation, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.physicalMap_at_output, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.physicalMap_at_input, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.physicalMap_trace, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.physicalMap_boundary, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalZeroSmooth, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.physicalMap_equation, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.smooth, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalZeroEnergy, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.finiteEnergy, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalZeroRecovery, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.nativeStrip, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.exists_nativeStrip, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.nativeStrip_eq_of_map_eq, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalZeroNewton, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_regionalZero_newton_radius, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalFamilyValues, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_uniform_regionalZero_value_bound, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_outer_displacement, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_shifted_displacement, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_maps, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_compact_shifted_regionalZero_maps, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.trineRegional_exponential_bound_tendsto_zero, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalFamilyJets, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoLocallyUniformlyOn_shifted_regionalZero_strips, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_jets, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalFamilyUniform, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_shifted_jets, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_regionalZero_jets_filter, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalFamilyNonstationary, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_separation, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_physicalMap_nonstationary, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_recovery_nonstationary, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_regionalZero_nativeStrip_nonstationary, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalFamilyEnergy, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalZeroData.energy_eq_add_of_class, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.trineRegionalFamily_tendsto_energy_of_eventually_class, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineRegionalFamilyFinite, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalBranchData, "inductive"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData, "inductive"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.recoveredStrip, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.recoveredStrip_map, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.exists_nonstationaryNeck, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.quotient, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.physicalJets, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.exists_uniformJetNeck, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineRegionalFamilyData.exists_energyNeck_of_class, "theorem")])]

  unless expected.size == 11 do
    throwError "Regional trine audit must check eleven implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 42 do
    throwError "Regional trine audit must check 42 required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 34 do
    throwError "Regional trine audit must require 34 public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 5 do
    throwError "Regional trine audit must require five public definitions"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 3 do
    throwError "Regional trine audit must require three public structures"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate regional trine implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Regional trine owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing regional trine implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Regional trine owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Regional trine owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Regional trine actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required regional trine declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate regional trine public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported regional trine public head: {name}"
      if isPrivateName name then
        throwError m!"Required regional trine head is private: {name}"
      unless names.contains name do
        throwError m!"Required regional trine head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required regional trine head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong regional trine declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive regional trine axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_TRINE_REGIONAL_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_TRINE_REGIONAL_ORIGIN {summary.compress}"
