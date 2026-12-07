module

public import JainFirst.Pairwise.NativeTrineCoherentClass
import all JainFirst.Pairwise.NativeTrineCoherentClass
public import JainFirst.Pairwise.NativeTrineCoherentEnergy
import all JainFirst.Pairwise.NativeTrineCoherentEnergy
public import JainFirst.Pairwise.NativeTrineCoherentIndexCap
import all JainFirst.Pairwise.NativeTrineCoherentIndexCap
public import JainFirst.Pairwise.NativeTrineCoherentIndex
import all JainFirst.Pairwise.NativeTrineCoherentIndex
public import JainFirst.Pairwise.NativeTrineCoherentSelectedInvariants
import all JainFirst.Pairwise.NativeTrineCoherentSelectedInvariants
import Lean

/-! Exhaustive actual-origin, public declaration-kind and recursive axiom audit
for the signed class, exact energy, retained native index and single-selection
assembly. All declarations from all five implementation modules, including
private and generated declarations, are audited. Eighteen required public
heads (sixteen theorems and two definitions) must be exported by their exact
originating modules. Only propext, Classical.choice and Quot.sound are allowed.
Strict compiler/source/output provenance is recorded separately. -/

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
    (`JainFirst.Pairwise.NativeTrineCoherentClass, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.eventually_nativeStrip_polygonClass_eq_add, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeStrip_classNeck, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeStrip_classNeck_of_originalLocalPacket, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentEnergy, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.eventually_nativeStrip_energy_eq_add, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeStrip_energyNeck, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeStrip_energyNeck_of_originalLocalPacket, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentIndexCap, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.coherentNativeIndexCap, "definition"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.coherentNativeIndexCap_pos, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.originalLocalPacket_selector_withCoherentIndexCap, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineNativeFullIndexTwo, "definition"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.nativeIndexData_fullIndexTwo, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.nativeIndex_of_originalLocalPacket_pairClass, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.nativeFullIndexTwo_of_originalLocalPacket_pairClass, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentIndex, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.nativeStrip_fullIndexTwo_of_originalLocalPacket_class, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.eventually_nativeStrip_fullIndexTwo_of_originalLocalPacket, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeStrip_indexNeck_of_originalLocalPacket, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentSelectedInvariants, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_commonClassEnergyIndexNeck, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.exists_selectedCoherentTrineClassEnergyIndex, "theorem")])]

  unless expected.size == 5 do
    throwError "Coherent trine audit must check five implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 18 do
    throwError "Coherent trine audit must check eighteen required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 16 do
    throwError "Coherent trine audit must require sixteen public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 2 do
    throwError "Coherent trine audit must require two public definitions"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 0 do
    throwError "Coherent trine audit must require no public structures"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate coherent trine implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Coherent trine owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing coherent trine implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Coherent trine owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Coherent trine owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Coherent trine actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required coherent trine declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate coherent trine public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported coherent trine public head: {name}"
      if isPrivateName name then
        throwError m!"Required coherent trine head is private: {name}"
      unless names.contains name do
        throwError m!"Required coherent trine head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required coherent trine head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong coherent trine declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive coherent trine axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_TRINE_COHERENT_INVARIANTS_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_TRINE_COHERENT_INVARIANTS_ORIGIN {summary.compress}"
