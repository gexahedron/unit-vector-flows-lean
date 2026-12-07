module

public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Native.NativeDiscFacePreglueTrine
public import JainFirst.Native.NativeDiscFacePreglueFaces
public import JainFirst.Native.NativeDiscFacePreglueTrineFibre
import all JainFirst.Native.NativeDiscFacePreglueOrdinary
import all JainFirst.Native.NativeDiscFacePreglueTrine
import all JainFirst.Native.NativeDiscFacePreglueFaces
import all JainFirst.Native.NativeDiscFacePreglueTrineFibre
import Lean

/-!
Exhaustive actual-origin and recursive axiom audit for four paper-bound
minimal-disc pregluing adapters: the complete original ordinary-stage
fibres, the retained trine critical configuration, the actual native
stationary-bubble face carrier, and the complete selected trine fibres.

The explicit table checks all 62 manually named public heads: twelve definitions
(including the OrdinaryFaceFibre and TrineFaceFibre abbreviations) and 50
theorems. Every actual-origin private/generated declaration is checked
recursively against Std3 as well. This is separate from the seven-origin
generic implementation audit. No weighted residual, class surgery,
correction, collar or full-building convergence assertion is certified.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Native.NativeDiscFacePreglueOrdinary, #[
      (`JainFirst.NativeDiscFacePreglue.ordinaryFaceMaslov, "definition"),
      (`JainFirst.NativeDiscFacePreglue.OrdinaryFaceFibre, "definition"),
      (`JainFirst.NativeDiscFacePreglue.ordinaryFaceFibre_lower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.ordinaryFaceFibre_upper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.ordinaryFibreDisc_physicalHolomorphic, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.ordinaryPreglue, "definition"),
      (`JainFirst.NativeDiscFacePreglue.ordinaryPreglue_stripMap, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.ordinaryPreglue_geometry, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.ordinaryPreglue_discClass, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueTrine, #[
      (`JainFirst.NativeDiscFacePreglue.trineAttachedDisc, "definition"),
      (`JainFirst.NativeDiscFacePreglue.trineAttachedDisc_disc, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineAttachedDisc_mark, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineAttachedDisc_holomorphic, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineAttachedDisc_class, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineAttachedDisc_maslov, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineAttachedDisc_attachment, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineNode_sideCoordinate, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePrincipal_endpoints, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue, "definition"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_stripMap, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_smooth, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_atOutput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_atInput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_atLower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_atUpper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_eq_principal_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_reverseFlow, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trinePreglue_rescaled_core, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueFaces, #[
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleData, "definition"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleOfData, "definition"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleSide, "definition"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleDisc, "definition"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue, "definition"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleSide_lower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleSide_upper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleDisc_lower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleDisc_upper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleDisc_lower_original, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubbleDisc_upper_original, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_lower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_upper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_stripMap, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_smooth, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_atOutput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_atInput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_atLower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_atUpper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_eq_chord_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_reverseFlow, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.stationaryBubblePreglue_rescaled_core, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueTrineFibre, #[
      (`JainFirst.NativeDiscFacePreglue.TrineFaceFibre, "definition"),
      (`JainFirst.NativeDiscFacePreglue.trineFibrePreglue, "definition"),
      (`JainFirst.NativeDiscFacePreglue.trineFaceFibre_lower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFaceFibre_upper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFaceFibre_eq_frozen, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFibreDisc_physicalHolomorphic, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFibrePreglue_stripMap, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFibrePreglue_geometry, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFibrePreglue_discClass, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFibrePreglue_eq_chord_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFibrePreglue_reverseFlow, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.trineFibrePreglue_rescaled_core, "theorem")])]
  unless scopes.size == 4 do
    throwError "Paper disc pregluing audit must check four implementation origins"
  let definitionCount := scopes.foldl (fun n scope ↦
    n + (scope.2.filter (fun head ↦ head.2 == "definition")).size) 0
  let theoremCount := scopes.foldl (fun n scope ↦
    n + (scope.2.filter (fun head ↦ head.2 == "theorem")).size) 0
  unless definitionCount == 12 && theoremCount == 50 do
    throwError "Paper disc pregluing audit must require twelve definitions and 50 theorems"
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
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated paper disc pregluing origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing paper disc pregluing implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Paper disc pregluing origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Paper disc pregluing origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty paper disc pregluing actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated paper disc pregluing required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported paper disc pregluing public head: {name}"
      if isPrivateName name then
        throwError m!"Required paper disc pregluing head is private: {name}"
      unless names.contains name do
        throwError m!"Required paper disc pregluing head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing paper disc pregluing declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating paper disc pregluing declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive paper disc pregluing axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_DISC_FACE_PREGLUE_PAPER_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_DISC_FACE_PREGLUE_PAPER_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 62 do
    throwError "Paper disc pregluing audit must check 62 distinct public declaration heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_DISC_FACE_PREGLUE_PAPER_SUMMARY {summary.compress}"
