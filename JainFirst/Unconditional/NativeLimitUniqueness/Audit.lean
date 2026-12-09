module

public import JainFirst.Unconditional.NativeLimitUniqueness.Accounting
public import JainFirst.Unconditional.NativeLimitUniqueness.Assembly
public import JainFirst.Unconditional.NativeLimitUniqueness.Consumer
public import JainFirst.Unconditional.NativeLimitUniqueness.Density
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscArea
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscAreaCore
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompactConvergence
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompare
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompareCore
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergy
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergyCore
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscFaces
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscNative
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscNativeLifts
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscSourceTranslation
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscStrip
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscStripExclusion
public import JainFirst.Unconditional.NativeLimitUniqueness.FamilyConsumers
public import JainFirst.Unconditional.NativeLimitUniqueness.Main
public import JainFirst.Unconditional.NativeLimitUniqueness.MixedNative
public import JainFirst.Unconditional.NativeLimitUniqueness.MixedNativeLifts
public import JainFirst.Unconditional.NativeLimitUniqueness.Reading
public import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslationCore
public import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslations
public import JainFirst.Unconditional.NativeLimitUniqueness.StripNative
public import JainFirst.Unconditional.NativeLimitUniqueness.StripNativeLifts
public import JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness
import all JainFirst.Unconditional.NativeLimitUniqueness.Accounting
import all JainFirst.Unconditional.NativeLimitUniqueness.Assembly
import all JainFirst.Unconditional.NativeLimitUniqueness.Consumer
import all JainFirst.Unconditional.NativeLimitUniqueness.Density
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscArea
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscAreaCore
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscCompactConvergence
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscCompare
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscCompareCore
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergy
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergyCore
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscFaces
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscNative
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscNativeLifts
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscSourceTranslation
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscStrip
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscStripExclusion
import all JainFirst.Unconditional.NativeLimitUniqueness.FamilyConsumers
import all JainFirst.Unconditional.NativeLimitUniqueness.Main
import all JainFirst.Unconditional.NativeLimitUniqueness.MixedNative
import all JainFirst.Unconditional.NativeLimitUniqueness.MixedNativeLifts
import all JainFirst.Unconditional.NativeLimitUniqueness.Reading
import all JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslationCore
import all JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslations
import all JainFirst.Unconditional.NativeLimitUniqueness.StripNative
import all JainFirst.Unconditional.NativeLimitUniqueness.StripNativeLifts
import all JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness
import Lean

/-! Exhaustive actual-origin, public-type, kind and recursive-axiom audit of every owned implementation module in the designated native-limit uniqueness contribution. All private and generated declarations are included by module ownership. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def nativeLimitAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => nativeLimitAuditEraseIndent f
  | .append f g =>
      .append (nativeLimitAuditEraseIndent f) (nativeLimitAuditEraseIndent g)
  | .group f behavior => .group (nativeLimitAuditEraseIndent f) behavior
  | .tag n f => .tag n (nativeLimitAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.NativeLimitUniqueness.Accounting, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.interiorMassWindow_disjoint, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.sum_reading_energies_le, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.exists_frequently_bounded_centre, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.Assembly, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.UnaryLimitUniqueness, "definition"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.face_fullConverges_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_interior_and_face_fullConverges, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.assembled_unary_fullConverges_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.unary_limit_uniqueness, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.Consumer, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.UnaryNativeLimitUniqueness, "definition"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.face_fullConverges_unique_lifts, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_interior_and_face_fullConverges_lifts, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.assembled_unary_fullConverges_unique_lifts, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.nativeConv_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.unary_nativeConv_uniqueness, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.Density, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.CompactMassReadback, "definition"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.locallyUniformOn_of_compact_strip, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.translated_values_locallyUniform, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.translated_compactMass_tendsto, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.interiorMassWindow, "definition"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.interiorMassWindow_compact, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.interiorMassWindow_slab, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.interiorMassWindow_subset, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.tendsto_interiorMassWindow, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.exists_positive_interior_mass, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.exists_positive_translated_mass, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscArea, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.discReading_positiveCore, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.originalMarkedDiscReading_positiveCore, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.originalMarkedDiscReading_exteriorMass_small, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscAreaCore, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.halfPlane_nonconstant_of_positive_area, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.physicalDisc_positiveCore, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscCompactConvergence, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.locallyUniformOn_of_compact_closed, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.mixedValues_of_compact_closed, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscCompare, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.comparisonHalfPlane_eq, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.comparisonBoundaryAffine_eq, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.discReadings_positive_affine, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.originalMarkedDiscReadings_positive_affine, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscCompareCore, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.comparisonHalfPlane, "definition"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.comparisonBoundaryAffine, "definition"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.comparisonBoundaryAffine_change_scale, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.disc_rescaled_limits_eq_of_ratios, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.disc_rescaled_limits_positive_affine, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergy, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.boundaryAffine_real_read, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.discReading_coreMass_tendsto, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.discReading_exteriorMass_small, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscEnergyCore, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.halfPlaneJets_mixed_values, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.halfPlaneJets_chart_local, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.boundaryAffine_add_node, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.physicalDisc_coreMass_tendsto, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.physicalDisc_exteriorMass_small, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscFaces, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.affineGauge_standardCayley, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.fibre_eq_of_affine_read, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.face_eq_of_affine_read, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscNative, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.normalizedFibre_halfPlane_smooth_area, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.faceDiscRead_smooth_area, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.nativeFace_area_pos_of_monotone, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.nativeFace_eq_of_retained_readings, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.nativeFace_eq_of_fullConverges, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.nativeFace_eq_of_fullConverges_of_monotone, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscNativeLifts, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.nativeFace_eq_of_fullConverges_lifts, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.nativeFace_eq_of_fullConverges_lifts_of_monotone, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.dist_le_of_core_capture, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.node_distance_le_boundaryCentre_distance, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.one_le_boundaryCentre_distance_of_side_ne, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.side_and_node_bound_of_core_overlap, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.side_and_node_bound_of_captured_mass, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscSourceTranslation, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.rescaledPoint_add_node, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.stripDiscReading_source_translation, "definition")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscStrip, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_strip_reading_and_discReading, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_strip_reading_and_originalMarkedDiscReading, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscStripExclusion, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.slab_le_boundaryCentre_distance, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.translated_slab_outside_boundary_core, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_positive_interior_mass_and_disc_exhaustion, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_strip_reading_and_disc_exhaustion, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.FamilyConsumers, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.stage_nativeConv_uniqueness, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.base_nativeConv_uniqueness, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.stage_nativeConv_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.base_nativeConv_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.trine_nativeConv_uniqueness, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.trine_nativeConv_unique, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.Main, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.stage_limit_uniqueness, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.base_limit_uniqueness, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.stage_fullConverges_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.base_fullConverges_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.trine_limit_uniqueness, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.trine_fullConverges_unique, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.MixedNative, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_interior_and_disc_fullConverges, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_positive_and_disc_fullConverges, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.MixedNativeLifts, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_interior_and_disc_fullConverges_lifts, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_positive_and_disc_fullConverges_lifts, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.Reading, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.ordinary_compactMassReadback, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.trine_compactMassReadback, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslationCore, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.stripMap_source_translation, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.complexMap_source_translation, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.source_translation_energy, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.source_translation_energy_tendsto, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.source_translation_compact_values, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.stripBrokenConverges_source_translation, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslations, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.exists_source_shifts_of_moduliPoint_eq, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.StripNative, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.interior_fullConverges_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_interior_and_positive_fullConverges, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.positive_fullConverges_unique, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.StripNativeLifts, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.interior_fullConverges_unique_lifts, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_interior_and_positive_fullConverges_lifts, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.positive_fullConverges_unique_lifts, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.map_eq_shift_of_bounded_centres, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.full_chords_eq_of_map_eq_shift, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.stripPoint_eq_of_bounded_centres, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.map_eq_shift_of_frequently_bounded_centres, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.energy_eq_of_map_eq_shift, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.single_reading_map_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.single_reading_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.not_single_and_broken_readings, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.broken_reading_unique, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.broken_reading_quotient_unique, "theorem")])]
  unless scopes.size == 28 do
    throwError "Native limit uniqueness must audit exactly 28 implementation origins"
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
  let owners := scopes.map Prod.fst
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
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeLimitUniqueness." then
      unless owners.contains imp.module do
        throwError m!"Imported native limit uniqueness source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated native limit uniqueness origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native limit uniqueness implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native limit uniqueness origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native limit uniqueness origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native limit uniqueness actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated native limit uniqueness required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native limit uniqueness public head: {name}"
      if isPrivateName name then
        throwError m!"Required native limit uniqueness head is private: {name}"
      unless names.contains name do
        throwError m!"Required native limit uniqueness head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing native limit uniqueness declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating native limit uniqueness declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native limit uniqueness axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((nativeLimitAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_LIMIT_UNIQUENESS_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_LIMIT_UNIQUENESS_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 114 do
    throwError "Native limit uniqueness must audit exactly 114 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_LIMIT_UNIQUENESS_SUMMARY {summary.compress}"
