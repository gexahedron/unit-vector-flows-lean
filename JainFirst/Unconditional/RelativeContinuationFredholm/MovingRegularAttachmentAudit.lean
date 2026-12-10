module

public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
import all JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment
public import JainFirst.Unconditional.ContinuationIdentityFace.Selected
import all JainFirst.Unconditional.ContinuationIdentityFace.Selected
import Lean

/-!
# Exhaustive audit of the actual retained moving selection

All declarations whose actual module origin is one of the four selection
modules are inventoried, including private and generated declarations.
The indexed identity constructor retains its original certificate in the same packet.
Required old selectors and identity regularity heads are checked alongside the
new literal state/neck Fredholm projections. Recursive axioms are limited to
propext, Classical.choice and Quot.sound. Complete types and required definition
bodies are printed so the retained witness and parameter restriction are visible.
-/

open Lean Elab Command

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs true
set_option maxHeartbeats 4200000

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment,
    `JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment,
    `JainFirst.Unconditional.ContinuationIdentityFace.Selected]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.NativeSectionChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "inductive"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.NativeSectionChosen.mk, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "constructor"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.genericChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.zeroChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.exists_identityCompatibleChosen, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.exists_retainedStageChoice, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.selectedSection_identity_stateDerivative, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.Adoption.select_retainedStageSection, `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedMovingSection_at_regularMember, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_retainedMovingRelative_nativeContinuationSection, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedMovingSection_at_regularMember_native, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedMovingSection_at_regularMember_identity_regular, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.nativeSectionChosen_stateDerivative_isFredholm, `JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.nativeSectionChosen_geometricDerivative_isFredholm, `JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.retainedMovingSection_at_regularMember_state_fredholm, `JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.retainedMovingSection_at_regularMember_geometric_fredholm, `JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.retainedMovingSection_at_regularMember_fredholm_and_identity, `JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.Selected.exists_indexedZeroSection, `JainFirst.Unconditional.ContinuationIdentityFace.Selected, "theorem")]
  let requiredNames := required.map Prod.fst
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate active moving implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Active moving implementation module is missing: {owner}"
    unless env.imports.any (fun imp => imp.module == owner && imp.isExported) do
      throwError m!"Active moving implementation needs a direct public import: {owner}"
    unless env.imports.any (fun imp => imp.module == owner && imp.importAll) do
      throwError m!"Active moving implementation needs a direct import-all: {owner}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, kind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate active moving required declaration: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner && publicEnv.contains name && !isPrivateName name do
      throwError m!"Required active moving declaration is missing, private, or has unknown origin: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing active moving required kernel information: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Required active moving declaration has no actual module: {name}"
    unless fullEnv.header.moduleNames[idx.toNat]! == owner && kindOf info == kind do
      throwError m!"Wrong active moving declaration origin or kind: {name}"
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ =>
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Active moving actual-origin inventory is empty: {owner}"
    for name in names do
      if allNames.contains name then
        throwError m!"Active moving declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Missing active moving actual-origin declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Active moving declaration has an open elaborated type: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive active moving axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
            let opts := opts.setBool `pp.deepTerms true
            let opts := opts.set `pp.maxSteps (1000000 : Nat)
            let opts := opts.setBool `pp.proofs true
            let opts := opts.setBool `pp.funBinderTypes true
            opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete active moving type rendering: {name}"
      let mut bodyFields : List (String × Json) := []
      if requiredNames.contains name then
        match info with
        | .defnInfo defn =>
          if defn.value.hasMVar || defn.value.hasFVar || defn.value.hasLooseBVars then
            throwError m!"Active moving required definition has an open body: {name}"
          let renderedBody ← liftTermElabM do
            withOptions (fun opts =>
                let opts := opts.setBool `pp.deepTerms true
                let opts := opts.set `pp.maxSteps (1000000 : Nat)
                let opts := opts.setBool `pp.proofs true
                let opts := opts.setBool `pp.funBinderTypes true
                opts.setBool `pp.letVarTypes true) do
              return (← Meta.ppExpr defn.value).pretty (width := 1000000)
          if renderedBody.contains '⋯' then
            throwError m!"Incomplete active moving definition rendering: {name}"
          bodyFields := [("definition_body",toJson renderedBody)]
        | _ => pure ()
      let row := Json.mkObj ([
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))] ++ bodyFields)
      logInfo m!"RELATIVE_ACTIVE_MOVING_DECLARATION {row.compress}"
    let moduleSummary := Json.mkObj [
      ("module",toJson owner.toString),
      ("declarations",toJson names.size),
      ("private",toJson ((names.filter isPrivateName).size)),
      ("exported",toJson ((names.filter publicEnv.contains).size))]
    logInfo m!"RELATIVE_ACTIVE_MOVING_ORIGIN {moduleSummary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_ACTIVE_MOVING_SUMMARY {summary.compress}"
