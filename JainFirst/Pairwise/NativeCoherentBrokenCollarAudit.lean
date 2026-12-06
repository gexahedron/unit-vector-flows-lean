module

public import JainFirst.Pairwise.NativeCoherentBrokenCollar
import all JainFirst.Pairwise.NativeCoherentBrokenCollar
public import JainFirst.Pairwise.NativeOrdinaryCoherentCollar
import all JainFirst.Pairwise.NativeOrdinaryCoherentCollar
public import JainFirst.Pairwise.NativeTrineCoherentCollar
import all JainFirst.Pairwise.NativeTrineCoherentCollar
public import JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly
import all JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly
public import JainFirst.Pairwise.NativeTrineCoherentCollarSelected
import all JainFirst.Pairwise.NativeTrineCoherentCollarSelected
public import JainFirst.Pairwise.NativeOrdinaryCoherentCollarSelected
import all JainFirst.Pairwise.NativeOrdinaryCoherentCollarSelected
public import JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection
import all JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection
import Lean

/-!
# Exhaustive audit of the original coherent broken collars

Every declaration originating in the seven implementation modules, including
private and generated declarations, is checked recursively against the
standard three axioms. The fifty-two required public heads have their
actual owners, visibility and kernel declaration kinds checked: thirty-eight
theorems, ten definitions and four structure inductives. An imported
substitute cannot satisfy a required public head.

The scope includes exact reciprocal neck parametrization, the same-family
ordinary and local-S consumers, restriction to a common later neck, the
actual selected local-S collar construction and the literal ordinary
coherent producer attachment and one original joint initial selection. The stronger native compactification
obligations retain their separate status. Compiler/source/output acceptance is recorded
separately; this audit source alone grants no proof status.
-/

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
    (`JainFirst.Pairwise.NativeCoherentBrokenCollar, #[
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.reciprocalNeckHomeomorph, "definition"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.reciprocalNeckHomeomorph_apply, "theorem"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.reciprocalNeckHomeomorph_symm_apply, "theorem"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.isOpenEmbedding_reciprocal, "theorem"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.collarOfOpenEmbedding, "definition"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.collarOfOpenEmbedding_apply_coe, "theorem"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.isOpenEmbedding_of_collar, "theorem"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.isOpenEmbedding_restrictRay, "theorem"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.faceCollarsOfOpenEmbedding, "definition"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.faceCollarsOfOpenEmbedding_chart, "theorem"),
      (`JainFirst.Analysis.NativeCoherentBrokenCollar.mem_tail_faceCollarsOfOpenEmbedding, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar, #[
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily, "inductive"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.nativeStrip, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.chart_eq_stripPoint, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.nativeStrip_class, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.nativeStrip_energy, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.restrict, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.restrict_neck, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.restrictParameter, "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.restrict_nativeStrip, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.CollarFamily.restrict_chart, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.exists_collarFamily, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentCollar, #[
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily, "inductive"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.nativeStrip, "definition"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.chart_eq_stripPoint, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.nativeStrip_class, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.nativeStrip_energy, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.restrict, "definition"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.restrict_neck, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.restrictParameter, "definition"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.restrict_nativeStrip, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.restrict_chart, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.exists_collarFamily, "theorem")]),
    (`JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly, #[
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.CommonCollarFamily, "inductive"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.commonOf, "definition"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.commonOf_necks, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.commonOf_ordinary_nativeStrip, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.commonOf_trine_nativeStrip, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly.exists_common_of_originalPacket, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCoherentCollarSelected, #[
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily.nativeStrip_eq_coherentNativeStrip, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.exists_collarFamily_of_originalLocalPacket, "theorem"),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar.exists_selectedCoherentTrineCollars, "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCoherentCollarSelected, #[
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.coherent_toGeneral_nativeStrip, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.exists_collarFamily_of_coherent, "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCoherentCollar.exists_coherentCollars_on_originalStageFamily, "theorem")]),
    (`JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection, #[
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection.OriginalTrineCollarSelection, "inductive"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection.selectedWeightOrder_with_originalCoherentTrineCollars, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection.OriginalTrineCollarSelection.exists_common_on_regularStageFamily, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection.OriginalTrineCollarSelection.exists_common_on_regularMember, "theorem"),
      (`JainFirst.Pairwise.NativeCoherentBrokenCollarInitialSelection.exists_selectedCommonCollars, "theorem")])]

  unless expected.size == 7 do
    throwError "Native coherent-broken-collar audit must check seven implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 52 do
    throwError "Native coherent-broken-collar audit must check fifty-two required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 38 do
    throwError "Native coherent-broken-collar audit must require thirty-eight public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 10 do
    throwError "Native coherent-broken-collar audit must require ten public definitions"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 4 do
    throwError "Native coherent-broken-collar audit must require four public structures"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate native coherent-broken-collar implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Native coherent-broken-collar owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native coherent-broken-collar implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native coherent-broken-collar owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native coherent-broken-collar owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Native coherent-broken-collar actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition", "inductive"].contains expectedKind do
        throwError m!"Unsupported required native coherent-broken-collar declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate native coherent-broken-collar public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native coherent-broken-collar public head: {name}"
      if isPrivateName name then
        throwError m!"Required native coherent-broken-collar head is private: {name}"
      unless names.contains name do
        throwError m!"Required native coherent-broken-collar head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required native coherent-broken-collar head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong native coherent-broken-collar declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native coherent-broken-collar axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_COHERENT_BROKEN_COLLAR_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_COHERENT_BROKEN_COLLAR_ORIGIN {summary.compress}"
