module

public import JainFirst.Unconditional.ContinuationInjectivity.Alignment
public import JainFirst.Unconditional.ContinuationInjectivity.RetainedAlignment
public import JainFirst.Unconditional.ContinuationInjectivity.PhysicalMaps
public import JainFirst.Unconditional.ContinuationInjectivity.Injectivity
public import JainFirst.Unconditional.ContinuationInjectivity.ManifoldShiftIntegral
public import JainFirst.Unconditional.ContinuationInjectivity.PhaseKernel
public import JainFirst.Unconditional.ContinuationInjectivity.ReferenceDerivative
public import JainFirst.Unconditional.ContinuationInjectivity.KernelPhase
public import JainFirst.Unconditional.ContinuationInjectivity.SameReference
public import JainFirst.Unconditional.ContinuationInjectivity.RetainedInjectivity
public import JainFirst.Unconditional.ContinuationInjectivity.RetainedFamilies
public import JainFirst.Unconditional.ContinuationInjectivity.Paper
import all JainFirst.Unconditional.ContinuationInjectivity.Alignment
import all JainFirst.Unconditional.ContinuationInjectivity.RetainedAlignment
import all JainFirst.Unconditional.ContinuationInjectivity.PhysicalMaps
import all JainFirst.Unconditional.ContinuationInjectivity.Injectivity
import all JainFirst.Unconditional.ContinuationInjectivity.ManifoldShiftIntegral
import all JainFirst.Unconditional.ContinuationInjectivity.PhaseKernel
import all JainFirst.Unconditional.ContinuationInjectivity.ReferenceDerivative
import all JainFirst.Unconditional.ContinuationInjectivity.KernelPhase
import all JainFirst.Unconditional.ContinuationInjectivity.SameReference
import all JainFirst.Unconditional.ContinuationInjectivity.RetainedInjectivity
import all JainFirst.Unconditional.ContinuationInjectivity.RetainedFamilies
import all JainFirst.Unconditional.ContinuationInjectivity.Paper
import Lean

/-!
Exhaustive actual-origin audit, independently authored from the implementation.
Every owned declaration, including private and generated declarations, receives
a declaration-kind, complete type, and recursive axiom record. Every definition
and opaque body is emitted in full, so a semantic contract cannot be hidden
behind an unexpanded definition name. Every required public head is checked for
its actual owner, export visibility and declaration kind. Owned axioms, unsafe
or partial declarations, and sorry expressions are rejected. Only the standard
three axioms are admitted recursively.

Compiler acceptance of this audit does not replace independent review of the
original theorem contract, the manuscript, or the bound compiler evidence.
-/

open Lean Elab Command

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- Retain all expression text while avoiding excessive indentation in logs. -/
private def continuationInjectivityAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => continuationInjectivityAuditEraseIndent f
  | .append f g =>
      .append (continuationInjectivityAuditEraseIndent f) (continuationInjectivityAuditEraseIndent g)
  | .group f behavior => .group (continuationInjectivityAuditEraseIndent f) behavior
  | .tag n f => .tag n (continuationInjectivityAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationInjectivity.Alignment, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.negative_necks_close_of_outer_approximation, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.positive_necks_close_of_outer_approximation, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.RetainedAlignment, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.eventually_retained_physical_displacement, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.eventually_negative_retained_outer_approximation, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.eventually_positive_retained_outer_approximation, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.negative_retained_necks_close, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.positive_retained_necks_close, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.PhysicalMaps, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.physicalShift, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.physicalShift_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.physicalShift_zero, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.continuous_physicalShift, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.physicalShift_shiftedPhysicalMap, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.tendsto_negative_physicalMaps, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.tendsto_positive_physicalMaps, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.eventually_negative_physical_neighbourhood, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.eventually_positive_physical_neighbourhood, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.Injectivity, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.negative_maps_neck_injective_of_phase, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.positive_maps_neck_injective_of_phase, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.ManifoldShiftIntegral, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.continuous_partial_strip_derivative, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.manifoldShiftIntegral_hasDerivAt_continuous, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.PhaseKernel, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.exists_same_reference_phase_kernel, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.isOpen_compact_graph_neighbourhood, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.same_reference_kernel_integral_eq_phase, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.ReferenceDerivative, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.reference_frame_zero, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.original_reference_point_derivative, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.partial_strip_derivative_of_zero_diagonal, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.KernelPhase, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.exists_unique_small_shift_of_fixed_kernel, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.SameReference, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.exists_same_reference_phase_unique_small_shift, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.RetainedInjectivity, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.negative_retained_neck_injective, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.positive_retained_neck_injective, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.RetainedFamilies, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections, "inductive"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.mk, "constructor"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.threshold, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.start_le, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.rate, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.constant, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.rate_pos, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.state, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.regional, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.norm_le, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.referenceNeck, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.reference_start, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.test, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.chart, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.chart_source, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.chart_graph, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.centre, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.normalized, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.functional, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.pullback, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.slice, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.map, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.OriginalSlicedCorrections.NeckInjective, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.NegativeFamilyNeckInjectivity, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.PositiveFamilyNeckInjectivity, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.negativeFamilyNeckInjectivity, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.positiveFamilyNeckInjectivity, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.CompactNeckInjectivity, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.compactNeckInjectivity, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.originalMovingInclusion_isometry, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.MovingNeckInjectivity, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.movingNeckInjectivity, "theorem")]),
    (`JainFirst.Unconditional.ContinuationInjectivity.Paper, #[
      (`JainFirst.Unconditional.ContinuationInjectivity.PaperNeckInjectivity, "definition"),
      (`JainFirst.Unconditional.ContinuationInjectivity.paperNeckInjectivity_of_nonnegative, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.paperNeckInjectivity, "theorem"),
      (`JainFirst.Unconditional.ContinuationInjectivity.retainedPaperNeckInjectivity, "theorem")])]
  unless scopes.size == 12 do
    throwError "Continuation injectivity must audit exactly twelve implementation origins"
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
  let fullExpr : Expr → String := fun e ↦
    (continuationInjectivityAuditEraseIndent (repr e)).pretty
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
  for owner in fullEnv.header.moduleNames do
    if owner.toString.startsWith "JainFirst.Unconditional.ContinuationInjectivity." then
      unless owners.contains owner do
        throwError m!"Imported continuation injectivity origin absent from inventory: {owner}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  let mut bodyCount := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Empty continuation injectivity public-head inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated continuation injectivity origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation injectivity implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation injectivity origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation injectivity origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty continuation injectivity actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated continuation injectivity required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported continuation injectivity public head: {name}"
      if isPrivateName name then
        throwError m!"Required continuation injectivity head is private: {name}"
      unless names.contains name do
        throwError m!"Required continuation injectivity head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing continuation injectivity declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut originBodies := 0
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating continuation injectivity declaration: {name}"
      if kindOf info == "axiom" then
        throwError m!"Owned continuation injectivity axiom is forbidden: {name}"
      if info.isUnsafe then
        throwError m!"Unsafe continuation injectivity declaration is forbidden: {name}"
      if info.isPartial then
        throwError m!"Partial continuation injectivity declaration is forbidden: {name}"
      if info.type.hasSorry then
        throwError m!"Sorry in continuation injectivity declaration type: {name}"
      if let some value := info.value? true then
        if value.hasSorry then
          throwError m!"Sorry in continuation injectivity declaration value: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation injectivity axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let body : Option Expr :=
        match info with
        | .defnInfo value => some value.value
        | .opaqueInfo value => some value.value
        | _ => none
      if body.isSome then
        originBodies := originBodies + 1
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("public", toJson (publicEnv.contains name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("full_type", toJson (fullExpr info.type)),
        ("required_type", if requiredNames.contains name then toJson (fullExpr info.type) else Json.null),
        ("definition_body", match body with | some value => toJson (fullExpr value) | none => Json.null),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_INJECTIVITY_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    bodyCount := bodyCount + originBodies
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size),
      ("definition_bodies", toJson originBodies)]
    logInfo m!"CONTINUATION_INJECTIVITY_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 66 do
    throwError "Continuation injectivity must audit exactly 66 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("definition_bodies", toJson bodyCount),
    ("no_owned_axioms", toJson true),
    ("no_unsafe", toJson true),
    ("no_partial", toJson true),
    ("no_sorry", toJson true),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_INJECTIVITY_SUMMARY {summary.compress}"
