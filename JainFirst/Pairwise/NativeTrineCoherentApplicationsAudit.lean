module

public import JainFirst.Pairwise.NativeTrineCoherentRecovery
import all JainFirst.Pairwise.NativeTrineCoherentRecovery
public import JainFirst.Pairwise.NativeTrineCoherentConvergence
import all JainFirst.Pairwise.NativeTrineCoherentConvergence
import Lean

/-! Exhaustive actual-origin and exported-API audit for the applications to
one coherent local-S correction family. Every declaration originating in
both implementation modules, including private and generated declarations,
must have recursive axioms confined to the standard three. The twenty
required public heads have their actual owners and declaration kinds checked:
two definitions and eighteen theorems. Compiler/source/complete-output
provenance is recorded separately; this audit source alone grants no compiler
acceptance. -/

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
    (`JainFirst.Pairwise.NativeTrineCoherentRecovery, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalMap, "definition"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalMap_eq_regionalZero, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.weak_equation, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.smooth, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalMap_equation, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.finiteEnergy, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.nativeStrip, "definition"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.nativeStrip_map, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.nativeStrip_map_original, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalMap_at_output, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalMap_at_input, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalMap_boundary, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeStrip, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.nativeStrip_eq_of_map_eq, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.toRegionalFamily_recoveredStrip_eq_nativeStrip, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentConvergence, #[
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nonstationaryNeck, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.physicalJets, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_uniformJetNeck, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nativeStrip_nonstationaryNeck_of_originalLocalPacket, "theorem"),
      (`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_uniformJetNeck_of_originalLocalPacket, "theorem")])]

  unless expected.size == 2 do
    throwError "Coherent trine audit must check two implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 20 do
    throwError "Coherent trine audit must check twenty required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 18 do
    throwError "Coherent trine audit must require eighteen public theorems"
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
      logInfo m!"NATIVE_TRINE_COHERENT_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_TRINE_COHERENT_ORIGIN {summary.compress}"
