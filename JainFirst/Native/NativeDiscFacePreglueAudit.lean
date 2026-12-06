module

public import JainFirst.Native.NativeDiscFacePreglueDomain
public import JainFirst.Native.NativeDiscFacePreglueDomainEstimates
public import JainFirst.Native.NativeDiscFacePreglueCutoff
public import JainFirst.Native.NativeDiscFacePreglueMap
public import JainFirst.Native.NativeDiscFacePreglueCompactification
public import JainFirst.Native.NativeDiscFacePreglueFibre
public import JainFirst.Native.NativeDiscFacePreglueConvergence
import all JainFirst.Native.NativeDiscFacePreglueDomain
import all JainFirst.Native.NativeDiscFacePreglueDomainEstimates
import all JainFirst.Native.NativeDiscFacePreglueCutoff
import all JainFirst.Native.NativeDiscFacePreglueMap
import all JainFirst.Native.NativeDiscFacePreglueCompactification
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Native.NativeDiscFacePreglueConvergence
import Lean

/-!
Exhaustive actual-origin and recursive axiom audit for the seven generic
minimal-disc face pregluing implementation modules. The explicit table checks
every manually named public declaration, with its expected declaration kind.
The actual-origin inventory also checks all private and generated declarations.

This covers the explicit domain map, its exterior estimate, the fixed cutoff,
the transported marked disc, its native compactification, the attachment to
the original Maslov-two evaluation fibre and exterior convergence of that same
native map. Paper specialization, the Floer
equation, nonlinear correction and the smoothing class identity are separate
obligations.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Native.NativeDiscFacePreglueDomain, #[
      (`JainFirst.NativeDiscFacePreglue.upperHalfPlane, "definition"),
      (`JainFirst.NativeDiscFacePreglue.standardCayley, "definition"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley, "definition"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_denominator_ne_zero, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_numerator_norm_le, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_norm_le_one, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_norm_eq_one_of_im_eq_zero, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_eq_one_of_cutoff_eq_zero, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_rescale_core, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.contDiffOn_cutoffCayley, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueDomainEstimates, #[
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_denominator_norm_ge, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_sub_one, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_norm_sub_one, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.cutoffCayley_norm_sub_one_le, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueCutoff, #[
      (`JainFirst.NativeDiscFacePreglue.insertionBump, "definition"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff, "definition"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_nonneg, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_le_one, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_one, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_zero, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_pos_zero, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_eq_zero, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_contDiff, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.sideCoordinate, "definition"),
      (`JainFirst.NativeDiscFacePreglue.sideCoordinate_re, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.sideCoordinate_im, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.sideCoordinate_contDiff, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.sideCoordinate_mem_halfPlane, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.abs_longitudinal_le_norm_sideCoordinate, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_sideCoordinate_eq_zero_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.sideCoordinate_attach_im, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.insertionCutoff_opposite_edge, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate, "definition"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_norm_le_one, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_attach_norm, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_opposite_edge, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_eq_one_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_contDiffOn, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.rescaledPoint, "definition"),
      (`JainFirst.NativeDiscFacePreglue.sideCoordinate_rescaledPoint, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_rescaled_core, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueMap, #[
      (`JainFirst.NativeDiscFacePreglue.sideBrane, "definition"),
      (`JainFirst.NativeDiscFacePreglue.sideTime, "definition"),
      (`JainFirst.NativeDiscFacePreglue.sideEndpoint, "definition"),
      (`JainFirst.NativeDiscFacePreglue.AttachedDisc, "inductive"),
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap, "definition"),
      (`JainFirst.NativeDiscFacePreglue.physicalMap, "definition"),
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap_smooth, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap_attached_boundary, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap_opposite_boundary, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap_eq_node_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.chordFlow_from_side, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.physicalMap_smooth, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.physicalMap_eq_chord_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.physicalMap_boundary, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.physicalMap_reverseFlow, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.physicalMap_rescaled_core, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueCompactification, #[
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap_tendsto_atBot, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap_tendsto_atTop, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.exists_compactifiedMap, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.compactifiedMap, "definition"),
      (`JainFirst.NativeDiscFacePreglue.compactifiedMap_stripMap, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.compactifiedMap_smooth, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.compactifiedMap_atOutput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.compactifiedMap_atInput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.compactifiedMap_atLower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.compactifiedMap_atUpper, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueFibre, #[
      (`JainFirst.NativeDiscFacePreglue.sideChordPoint, "definition"),
      (`JainFirst.NativeDiscFacePreglue.fibreRepresentative, "definition"),
      (`JainFirst.NativeDiscFacePreglue.fibreRepresentative_quotient, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibreRepresentative_at_node, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibreDisc, "definition"),
      (`JainFirst.NativeDiscFacePreglue.fibreDisc_holomorphic, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibreDisc_class, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibreDisc_maslov, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue, "definition"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_stripMap, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_smooth, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_atOutput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_atInput, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_atLower, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_atUpper, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_eq_chord_of_far, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_reverseFlow, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.rescaledPoint_mem_closedStrip, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_rescaled_core, "theorem")]),
    (`JainFirst.Native.NativeDiscFacePreglueConvergence, #[
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_norm_sub_one_le, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.discCoordinate_tendstoUniformlyOn, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.markedDiscMap_tendstoUniformlyOn, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.physicalMap_tendstoUniformlyOn, "theorem"),
      (`JainFirst.NativeDiscFacePreglue.fibrePreglue_tendstoUniformlyOn, "theorem")])]
  unless scopes.size == 7 do
    throwError "Disc face pregluing audit must check seven implementation origins"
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
      throwError m!"Repeated disc face pregluing origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc face pregluing implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc face pregluing origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc face pregluing origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc face pregluing actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc face pregluing required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc face pregluing public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc face pregluing head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc face pregluing head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc face pregluing declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc face pregluing declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc face pregluing axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_DISC_FACE_PREGLUE_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_DISC_FACE_PREGLUE_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 91 do
    throwError "Disc face pregluing audit must check 91 distinct public declaration heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_DISC_FACE_PREGLUE_SUMMARY {summary.compress}"
