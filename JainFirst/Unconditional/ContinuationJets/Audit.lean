module

public import JainFirst.Unconditional.ContinuationJets.Displacement
import all JainFirst.Unconditional.ContinuationJets.Displacement
public import JainFirst.Unconditional.ContinuationJets.ComponentValues
import all JainFirst.Unconditional.ContinuationJets.ComponentValues
public import JainFirst.Unconditional.ContinuationJets.C0GradientNormalized
import all JainFirst.Unconditional.ContinuationJets.C0GradientNormalized
public import JainFirst.Unconditional.ContinuationJets.C0Gradient
import all JainFirst.Unconditional.ContinuationJets.C0Gradient
public import JainFirst.Unconditional.ContinuationJets.C0GradientOpen
import all JainFirst.Unconditional.ContinuationJets.C0GradientOpen
public import JainFirst.Unconditional.ContinuationJets.CompactValues
import all JainFirst.Unconditional.ContinuationJets.CompactValues
public import JainFirst.Unconditional.ContinuationJets.C0GradientTame
import all JainFirst.Unconditional.ContinuationJets.C0GradientTame
public import JainFirst.Unconditional.ContinuationJets.C0SmoothOpen
import all JainFirst.Unconditional.ContinuationJets.C0SmoothOpen
public import JainFirst.Unconditional.ContinuationJets.C0SmoothTame
import all JainFirst.Unconditional.ContinuationJets.C0SmoothTame
public import JainFirst.Unconditional.ContinuationJets.C0Smooth
import all JainFirst.Unconditional.ContinuationJets.C0Smooth
public import JainFirst.Unconditional.ContinuationJets.CorrectionDecay
import all JainFirst.Unconditional.ContinuationJets.CorrectionDecay
import Lean

/-! Exhaustive actual-origin, public-type, kind and recursive-axiom audit of every owned implementation module in the designated continuation physical jets contribution. All private and generated declarations are included by module ownership. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def continuationJetsAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => continuationJetsAuditEraseIndent f
  | .append f g =>
      .append (continuationJetsAuditEraseIndent f) (continuationJetsAuditEraseIndent g)
  | .group f behavior => .group (continuationJetsAuditEraseIndent f) behavior
  | .tag n f => .tag n (continuationJetsAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationJets.Displacement, #[
      (`JainFirst.Unconditional.ContinuationJets.exists_readout_displacement, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.exists_uniform_physical_displacement, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.eventually_physical_displacement, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.ComponentValues, #[
      (`JainFirst.Unconditional.ContinuationJets.locallyUniformOn_closedStrip_of_compact, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.negative_component_values, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.positive_component_values, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.C0GradientNormalized, #[
      (`JainFirst.Unconditional.ContinuationJets.not_normalized_plane_of_locallyUniformly, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.not_normalized_halfPlane_of_locallyUniformly, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.C0Gradient, #[
      (`JainFirst.Unconditional.ContinuationJets.not_normalized_graph_of_locallyUniformly, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.no_graph_gradient_blowup_of_locallyUniformly, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.graph_compact_gradient_bound_of_locallyUniformly, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.C0GradientOpen, #[
      (`JainFirst.Unconditional.ContinuationJets.not_normalized_open_graph_of_locallyUniformly, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.CompactValues, #[
      (`JainFirst.Unconditional.ContinuationJets.exists_compact_target_of_uniform_convergence_on_compact, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.exists_compact_target_of_locallyUniformlyOn, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.C0GradientTame, #[
      (`JainFirst.Unconditional.ContinuationJets.tame_graph_compact_gradient_bound_of_locallyUniformly, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.C0SmoothOpen, #[
      (`JainFirst.Unconditional.ContinuationJets.open_graph_window_smooth_readback_eventually, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.C0SmoothTame, #[
      (`JainFirst.Unconditional.ContinuationJets.tame_graph_window_smooth_readback_eventually, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.C0Smooth, #[
      (`JainFirst.Unconditional.ContinuationJets.graph_readout_jets_of_locallyUniformly, "theorem")]),
    (`JainFirst.Unconditional.ContinuationJets.CorrectionDecay, #[
      (`JainFirst.Unconditional.ContinuationJets.tendsto_norm_of_exponential_bound, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.negative_coherent_component_values, "theorem"),
      (`JainFirst.Unconditional.ContinuationJets.positive_coherent_component_values, "theorem")])]
  unless scopes.size == 11 do
    throwError "Continuation physical jets must audit exactly 11 implementation origins"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationJets." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation physical jets source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Incomplete continuation physical jets public-head audit inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated continuation physical jets origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation physical jets implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation physical jets origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation physical jets origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty continuation physical jets actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated continuation physical jets required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported continuation physical jets public head: {name}"
      if isPrivateName name then
        throwError m!"Required continuation physical jets head is private: {name}"
      unless names.contains name do
        throwError m!"Required continuation physical jets head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing continuation physical jets declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating continuation physical jets declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation physical jets axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((continuationJetsAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_JETS_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_JETS_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 21 do
    throwError "Continuation physical jets must audit exactly 21 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_JETS_SUMMARY {summary.compress}"

