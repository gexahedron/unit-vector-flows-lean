module

public import JainFirst.Pairwise.NativeTrineCorrectionRecovery
import all JainFirst.Pairwise.NativeTrineCorrectionRecovery
public import JainFirst.Pairwise.NativeTrineCorrectionInvariants
import all JainFirst.Pairwise.NativeTrineCorrectionInvariants
public import JainFirst.Pairwise.NativeTrineCorrectionFinite
import all JainFirst.Pairwise.NativeTrineCorrectionFinite
public import JainFirst.Pairwise.NativeTrineCorrectionConvergence
import all JainFirst.Pairwise.NativeTrineCorrectionConvergence
public import JainFirst.Pairwise.NativeTrineCorrectionSelected
import all JainFirst.Pairwise.NativeTrineCorrectionSelected
import Lean

/-! Exhaustive actual-origin/private/generated/public-API and recursive Std3 audit
for actual native recovery of the original retained trine correction family.
Strict source and artifact hashes are bound by the external build receipts. -/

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
    (`JainFirst.Pairwise.NativeTrineCorrectionRecovery, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingCorrectionData.physicalMap_equation, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingCorrectionData.nativeStrip, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingCorrectionData.nativeStrip_map, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingCorrectionData.exists_nativeStrip, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCorrectionInvariants, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_nativeStrip_nonstationary, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.eventually_nativeStrip_class_eq_add, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.eventually_nativeStrip_weight_eq_mul, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.eventually_nativeStrip_energy_eq_add, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_nativeCorrectionIndex, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCorrectionFinite, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingFiniteFamilyData.recoveredStrip, "definition"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingFiniteFamilyData.recoveredStrip_map, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightClassGluingFiniteFamilyData.recoveredStrip_class, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightClassGluingFiniteFamilyData.recoveredStrip_weight, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightNativeGluingFiniteFamilyData.recoveredStrip_native, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightNativeGluingFiniteFamilyData.recoveredStrip_nonstationary, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightNativeCurveGluingFiniteFamilyData.recoveredStrip_curve, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightNativeGluingFiniteFamilyData.exists_neck_recoveredStrip_outside_compacts, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCorrectionConvergence, #[
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_shifted_correction_jets, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_correction_jets_filter, "theorem"),
      (`JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.stripBrokenConverges_nativeCorrections, "theorem")]),
    (`JainFirst.Pairwise.NativeTrineCorrectionSelected, #[
      (`JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_actualNativeGluing, "theorem")])]
  unless expected.size == 5 do
    throwError "Native correction recovery audit must check exactly five implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 21 do
    throwError "Native correction recovery audit must check exactly 21 public declaration heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate native correction recovery implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Native correction recovery owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native correction recovery implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native correction recovery owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native correction recovery owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Native correction recovery actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless expectedKind == "theorem" || expectedKind == "definition" do
        throwError m!"Unsupported required native correction recovery declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate native correction recovery public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native correction recovery public head: {name}"
      if isPrivateName name then
        throwError m!"Required native correction recovery head is private: {name}"
      unless names.contains name do
        throwError m!"Required native correction recovery head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required native correction recovery head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong native correction recovery declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native correction recovery axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_CORRECTION_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_CORRECTION_ORIGIN {summary.compress}"
