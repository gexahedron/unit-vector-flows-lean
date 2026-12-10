module

public import JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter
import all JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter
public import JainFirst.Unconditional.ContinuationLocalFullness.RealCoordinate
import all JainFirst.Unconditional.ContinuationLocalFullness.RealCoordinate
public import JainFirst.Unconditional.ContinuationLocalFullness.Curve
import all JainFirst.Unconditional.ContinuationLocalFullness.Curve
public import JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology
import all JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology
public import JainFirst.Unconditional.ContinuationLocalFullness.NativeRecovery
import all JainFirst.Unconditional.ContinuationLocalFullness.NativeRecovery
public import JainFirst.Unconditional.ContinuationLocalFullness.Recovery
import all JainFirst.Unconditional.ContinuationLocalFullness.Recovery
public import JainFirst.Unconditional.ContinuationLocalFullness.Paper
import all JainFirst.Unconditional.ContinuationLocalFullness.Paper
import Lean

/-!
# Exhaustive continuation local-fullness axiom and origin audit

All originating declarations, including private and generated declarations,
are recursively checked against propext, Classical.choice and Quot.sound.
The 34 required public heads are checked for actual module origin, export
visibility and kernel declaration kind. No imported substitute can satisfy
a required head. Compiler and original-contract evidence remain separate.
-/

open Lean Elab Command

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs true
set_option maxHeartbeats 3200000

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
    (`JainFirst.Unconditional.ContinuationLocalFullness.FixedParameter, #[
      (`JainFirst.Unconditional.ContinuationLocalFullness.NativeFibre, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.FixedStateZeros, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.FixedRegionalZeros, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.FixedRegionalNative, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.fixedParameterZeroHomeomorph, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.fixedParameterZeroHomeomorph_readout, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.fixedRegionalZeros_isOpen, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.fixedRegionalNative_isOpen, "theorem")]),
    (`JainFirst.Unconditional.ContinuationLocalFullness.RealCoordinate, #[
      (`JainFirst.Unconditional.ContinuationLocalFullness.exists_native_realCoordinate, "theorem")]),
    (`JainFirst.Unconditional.ContinuationLocalFullness.Curve, #[
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeMap, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.HasRetainedIndexOneMap, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.IndexOneFibre, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.exists_realCoordinate_of_retainedIndexOne, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeRay_isOpenEmbedding, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay_isOpenEmbedding, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay_localFullness, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.indexOneRay_openInterval, "theorem")]),
    (`JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology, #[
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStripTopology, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStrip_map_injective, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStripMap, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStripMapHomeomorph, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStripMapHomeomorph_apply, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStripSubfibreHomeomorph, "definition")]),
    (`JainFirst.Unconditional.ContinuationLocalFullness.NativeRecovery, #[
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStripRay_isOpenEmbedding, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.nativeStripRay_openInterval, "theorem")]),
    (`JainFirst.Unconditional.ContinuationLocalFullness.Recovery, #[
      (`JainFirst.Unconditional.ContinuationLocalFullness.retainedRecoveryRay, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.retainedRecoveryRay_readout, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.retainedCorrections_localFullness, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.retainedCorrections_isOpenEmbedding, "theorem")]),
    (`JainFirst.Unconditional.ContinuationLocalFullness.Paper, #[
      (`JainFirst.Unconditional.ContinuationLocalFullness.FixedFibreLocalFullness, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.fixedFibre_localFullness, "theorem"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.PaperLocalFullness, "definition"),
      (`JainFirst.Unconditional.ContinuationLocalFullness.paper_localFullness, "theorem")])]

  unless expected.size == 7 do
    throwError "Continuation local-fullness audit must check seven implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 34 do
    throwError "Continuation local-fullness audit must check thirty-four required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 18 do
    throwError "Continuation local-fullness audit must require eighteen public theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 16 do
    throwError "Continuation local-fullness audit must require sixteen public definitions"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 0 do
    throwError "Continuation local-fullness audit must require no public structures"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate continuation local-fullness implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Continuation local-fullness owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation local-fullness implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation local-fullness owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation local-fullness owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Continuation local-fullness actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required continuation local-fullness declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate continuation local-fullness public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported continuation local-fullness public head: {name}"
      if isPrivateName name then
        throwError m!"Required continuation local-fullness head is private: {name}"
      unless names.contains name do
        throwError m!"Required continuation local-fullness head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required continuation local-fullness head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong continuation local-fullness declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
        if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
          throwError m!"Required continuation-local-fullness head has an open elaborated type: {name}"
        let renderedType ← liftTermElabM do
          -- Keep readable notation, but print every proof term and binder type.
          -- Reject any remaining finite-budget omission below.
          withOptions (fun opts =>
            let opts := opts.setBool `pp.deepTerms true
            let opts := opts.set `pp.maxSteps (10000000 : Nat)
            let opts := opts.setBool `pp.proofs true
            let opts := opts.setBool `pp.funBinderTypes true
            opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr info.type).pretty (width := 1000000)
        if renderedType.contains '⋯' then
          throwError m!"Incomplete continuation-local-fullness public type rendering: {name}"
        let row := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson expectedKind),
          ("level_parameters", toJson (info.levelParams.map Name.toString)),
          ("type_fingerprint", toJson ((hash info.type).toNat)),
          ("type", toJson renderedType)]
        logInfo m!"CONTINUATION_LOCAL_FULLNESS_PUBLIC {row.compress}"
        if expectedKind == "definition" then
          let .defnInfo declaration := info
            | throwError m!"Continuation local-fullness contract head is not a definition: {name}"
          if declaration.value.hasMVar || declaration.value.hasFVar ||
              declaration.value.hasLooseBVars then
            throwError m!"Continuation local-fullness contract definition has an open body: {name}"
          let renderedBody ← liftTermElabM do
            withOptions (fun opts =>
                let opts := opts.setBool `pp.deepTerms true
                let opts := opts.set `pp.maxSteps (10000000 : Nat)
                let opts := opts.setBool `pp.proofs true
                let opts := opts.setBool `pp.funBinderTypes true
                opts.setBool `pp.letVarTypes true) do
              return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
          if renderedBody.contains '⋯' then
            throwError m!"Incomplete continuation local-fullness contract body rendering: {name}"
          let contractRow := Json.mkObj [
            ("name", toJson name.toString),
            ("module", toJson owner.toString),
            ("body_fingerprint", toJson ((hash declaration.value).toNat)),
            ("body", toJson renderedBody)]
          logInfo m!"CONTINUATION_LOCAL_FULLNESS_CONTRACT {contractRow.compress}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation local-fullness axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_LOCAL_FULLNESS_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_LOCAL_FULLNESS_ORIGIN {summary.compress}"
