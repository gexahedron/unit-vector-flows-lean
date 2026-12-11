module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.Generic
public import JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks
public import JainFirst.Unconditional.HomotopyCompositionPreglue.Selected
public import JainFirst.Unconditional.HomotopyCompositionPreglue.Main
public import JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness
public import JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits
public import JainFirst.Unconditional.HomotopyCompositionPreglue.Application
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Generic
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Selected
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Main
import all JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness
import all JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits
import all JainFirst.Unconditional.HomotopyCompositionPreglue.Application
import Lean

/-! Exhaustive actual-origin, complete-public-type, contract-definition and
recursive Std3 audit of the seven composition-preglue implementation modules.
Every private/generated originating declaration is inspected. All 54 explicit
public heads are required at their exact owner and declared kind: 26 theorems,
16 definitions or abbreviations, and six structures with their constructors.
Projection kinds are observed from the actual environment, never guessed.
Readable complete types and raw expression trees are retained. The complete
bodies of all 16 explicit definitions, and every other actual-origin
definition, are printed. New axioms, unsafe/partial declarations and recursive
dependencies outside propext, Classical.choice and Quot.sound are rejected. -/

open Lean Elab Command

set_option maxHeartbeats 4800000

/-- Keep every representation fragment while avoiding generated indentation. -/
private def compositionPreglueAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => compositionPreglueAuditEraseIndent f
  | .append f g =>
      .append (compositionPreglueAuditEraseIndent f) (compositionPreglueAuditEraseIndent g)
  | .group f behavior => .group (compositionPreglueAuditEraseIndent f) behavior
  | .tag n f => .tag n (compositionPreglueAuditEraseIndent f)

-- Audit-local diagnostic transport: keep stderr outside both command capture scopes.
set_option stderrAsMessages false

run_cmd do
  let emitAuditRow (message : String) : IO Unit := do
    let stderr ← IO.getStderr
    stderr.putStrLn message
    stderr.flush
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Main,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.Application]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.compositionFormula, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.compositionFormula_left, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.compositionFormula_right, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.compositionRaw, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.compositionPreglue, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.CompositionPreglueAt, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "inductive"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.CompositionPreglueAt.mk, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "constructor"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.compositionPreglueAt_of_good, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.eventually_compositionPreglueAt, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.exists_compositionPreglueAt, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.CompositionTracks, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "inductive"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.CompositionTracks.mk, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "constructor"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.CompositionPreglueAt.atLower, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.CompositionPreglueAt.atUpper, `JainFirst.Unconditional.HomotopyCompositionPreglue.Generic, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.movingTrack_nonpos, `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.movingTrack_one_le, `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.movingTrack_opposite_start, `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.movingTrack_opposite_finish, `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.movingCompositionTracks, `JainFirst.Unconditional.HomotopyCompositionPreglue.Tracks, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.MatchedPair, `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedCoordinates, `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedPreglue, `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedPreglueAt, `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected, "inductive"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedPreglueAt.mk, `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected, "constructor"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedPreglueAt_of_generic, `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.exists_selectedPreglueAt, `JainFirst.Unconditional.HomotopyCompositionPreglue.Selected, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.middleChords_finite, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.outerChords_finite, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.FullZeroIndexPairs, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.fullZeroIndexPair, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.fullZeroIndexPairs_finite, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.exists_uniformSelectedPreglues, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedSplice_exact_middle, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedPreglue_relative_residual, `JainFirst.Unconditional.HomotopyCompositionPreglue.Main, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.RetainedNativeIndexAt, `JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.exists_native_isolating_neighborhood, `JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.finite_native_indexZero_fibre, `JainFirst.Unconditional.HomotopyCompositionPreglue.NativeFiniteness, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedOrderedThresholds, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "inductive"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedOrderedThresholds.mk, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "constructor"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedThresholds, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedOrderedPacket, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "inductive"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedOrderedPacket.mk, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "constructor"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedPacket, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedIndexZeroSingleLevel, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedIndexZeroUnbrokenConvergence, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.selected_indexZero_subsequence, `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedLimits, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalRegularIndexAt, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.retainedNativeIndexAt_of_original_index, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.oppositeCompositionInput, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.oppositeCompositionOutput, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "definition"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalSelectedFibreInputs, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "inductive"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalSelectedFibreInputs.mk, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "constructor"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalSelectedFibreInputs.finite, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "theorem"),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.exists_uniformSelectedPreglues_of_original_limits, `JainFirst.Unconditional.HomotopyCompositionPreglue.Application, "theorem")]
  unless owners.size == 7 && required.size == 54 do
    throwError "Homotopy composition-preglue implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.HomotopyCompositionPreglue.compositionFormula,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.compositionRaw,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.compositionPreglue,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.MatchedPair,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.selectedCoordinates,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.selectedPreglue,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.FullZeroIndexPairs,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.fullZeroIndexPair,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.RetainedNativeIndexAt,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedThresholds,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.selectedOrderedPacket,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedIndexZeroSingleLevel,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.SelectedIndexZeroUnbrokenConvergence,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalRegularIndexAt,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.oppositeCompositionInput,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.oppositeCompositionOutput]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Homotopy composition-preglue contract definition is absent from required inventory: {contractName}"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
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
      throwError m!"Duplicate homotopy-composition-preglue implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing homotopy-composition-preglue implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Homotopy-composition-preglue owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Homotopy-composition-preglue owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Homotopy-composition-preglue owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.HomotopyCompositionPreglue." then
      unless owners.contains imp.module do
        throwError m!"Imported homotopy-composition-preglue source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate homotopy-composition-preglue required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required homotopy-composition-preglue head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported homotopy-composition-preglue public head: {name}"
    if isPrivateName name then
      throwError m!"Required homotopy-composition-preglue public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required homotopy-composition-preglue head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required homotopy-composition-preglue head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required homotopy-composition-preglue head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required homotopy-composition-preglue head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required homotopy-composition-preglue head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' ||
          renderedType.startsWith "failed to pretty print expression" ||
          renderedType.startsWith "[Error pretty printing expression:" then
        throwError m!"Incomplete homotopy-composition-preglue public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType),
        ("raw_type", toJson ((compositionPreglueAuditEraseIndent (repr info.type)).pretty))]
      liftIO <| emitAuditRow s!"HOMOTOPY_COMPOSITION_PREGLUE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Homotopy composition-preglue contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Homotopy composition-preglue contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' ||
            renderedBody.startsWith "failed to pretty print expression" ||
            renderedBody.startsWith "[Error pretty printing expression:" then
          throwError m!"Incomplete homotopy-composition-preglue contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody),
          ("raw_body", toJson ((compositionPreglueAuditEraseIndent (repr declaration.value)).pretty))]
        liftIO <| emitAuditRow s!"HOMOTOPY_COMPOSITION_PREGLUE_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Group once by the compiler's recorded origin. Namespace matching would
  -- omit private and generated declarations and is deliberately not used.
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
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Homotopy-composition-preglue actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Homotopy-composition-preglue actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let info := (fullEnv.find? name).get!
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in homotopy-composition-preglue: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial homotopy-composition-preglue declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open actual-origin homotopy-composition-preglue type: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive homotopy-composition-preglue axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let renderedActualType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedActualType.contains '⋯' ||
          renderedActualType.startsWith "failed to pretty print expression" ||
          renderedActualType.startsWith "[Error pretty printing expression:" then
        throwError m!"Incomplete actual-origin homotopy-composition-preglue type: {name}"
      if !contractDefinitions.contains name then
        match info with
        | .defnInfo declaration =>
          if declaration.value.hasMVar || declaration.value.hasFVar ||
              declaration.value.hasLooseBVars then
            throwError m!"Open generated homotopy-composition-preglue definition body: {name}"
          let renderedBody ← liftTermElabM do
            withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
              return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
          if renderedBody.contains '⋯' ||
              renderedBody.startsWith "failed to pretty print expression" ||
              renderedBody.startsWith "[Error pretty printing expression:" then
            throwError m!"Incomplete generated homotopy-composition-preglue body: {name}"
          let bodyRow := Json.mkObj [
            ("name", toJson name.toString),
            ("module", toJson owner.toString),
            ("explicit_contract", toJson false),
            ("body_fingerprint", toJson ((hash declaration.value).toNat)),
            ("body", toJson renderedBody),
            ("raw_body", toJson ((compositionPreglueAuditEraseIndent (repr declaration.value)).pretty))]
          liftIO <| emitAuditRow s!"HOMOTOPY_COMPOSITION_PREGLUE_CONTRACT {bodyRow.compress}"
        | _ => pure ()
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedActualType),
        ("raw_type", toJson ((compositionPreglueAuditEraseIndent (repr info.type)).pretty)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      liftIO <| emitAuditRow s!"HOMOTOPY_COMPOSITION_PREGLUE_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("contract_definitions", toJson ((contractDefinitions.filter (fun n ↦ moduleRequired.any (fun row ↦ row.1 == n))).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    liftIO <| emitAuditRow s!"HOMOTOPY_COMPOSITION_PREGLUE_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("contract_definitions", toJson contractDefinitions.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  liftIO <| emitAuditRow s!"HOMOTOPY_COMPOSITION_PREGLUE_TOTAL {summary.compress}"
