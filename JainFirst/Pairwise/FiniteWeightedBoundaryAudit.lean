module

public import JainFirst.Pairwise.FiniteWeightedBoundary
import all JainFirst.Pairwise.FiniteWeightedBoundary
import Lean

/-! Exhaustive actual-origin, public-type and recursive-axiom audit of the
finite weighted boundary adapter on original generator carriers. -/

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
    (`JainFirst.Pairwise.FiniteWeightedBoundary, #[
      (`JainFirst.Pairwise.FiniteWeightedBoundary.countMatrix, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.countLinearMap, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.countMatrix_eq_of_fibreEquiv, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.countMatrix_eq_one_of_identity_fibres, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.countMatrix_reverse, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.PairFibre, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.pairWeight, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.pair_sum, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.ChainBoundary, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.chainBoundaryWeight, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.chainBoundary_sum, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.chainMap_matrix_of_boundary_sum, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.chainMap_of_boundary_sum, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.chainMap_of_boundary_equiv, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.HomotopyBoundary, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.homotopyBoundaryWeight, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.homotopyBoundary_sum, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.homotopy_matrix_of_boundary_sum, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.homotopy_of_boundary_sum, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.homotopy_of_boundary_equiv, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.transportMap, "definition"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.transportMap_comp, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.transportMap_add, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.transportMap_id, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.transportMap_eq_of_intertwines, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.chainMap_conjugate, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.homotopy_conjugate, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.chainMap_matrix_transpose, "theorem"),
      (`JainFirst.Pairwise.FiniteWeightedBoundary.homotopy_matrix_transpose, "theorem")])]
  unless expected.size == 1 do
    throwError "Finite weighted boundary audit must check one implementation origin"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 29 do
    throwError "Finite weighted boundary audit must check twenty-nine public heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate finite weighted boundary implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Finite weighted boundary owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing finite weighted boundary implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Finite weighted boundary owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Finite weighted boundary owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Finite weighted boundary actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "definition"].contains expectedKind do
        throwError m!"Unsupported required finite weighted boundary declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate finite weighted boundary public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported finite weighted boundary public head: {name}"
      if isPrivateName name then
        throwError m!"Required finite weighted boundary head is private: {name}"
      unless names.contains name do
        throwError m!"Required finite weighted boundary head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required finite weighted boundary head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong finite weighted boundary declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
        if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
          throwError m!"Required finite-weighted-boundary head has an open elaborated type: {name}"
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
          throwError m!"Incomplete finite-weighted-boundary public type rendering: {name}"
        let row := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson expectedKind),
          ("level_parameters", toJson (info.levelParams.map Name.toString)),
          ("type_fingerprint", toJson ((hash info.type).toNat)),
          ("type", toJson renderedType)]
        logInfo m!"FINITE_WEIGHTED_BOUNDARY_PUBLIC {row.compress}"
        if expectedKind == "definition" then
          let .defnInfo declaration := info
            | throwError m!"Finite weighted boundary contract head is not a definition: {name}"
          if declaration.value.hasMVar || declaration.value.hasFVar ||
              declaration.value.hasLooseBVars then
            throwError m!"Finite weighted boundary contract definition has an open body: {name}"
          let renderedBody ← liftTermElabM do
            withOptions (fun opts =>
                let opts := opts.setBool `pp.deepTerms true
                let opts := opts.set `pp.maxSteps (10000000 : Nat)
                let opts := opts.setBool `pp.proofs true
                let opts := opts.setBool `pp.funBinderTypes true
                opts.setBool `pp.letVarTypes true) do
              return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
          if renderedBody.contains '⋯' then
            throwError m!"Incomplete finite weighted boundary contract body rendering: {name}"
          let contractRow := Json.mkObj [
            ("name", toJson name.toString),
            ("module", toJson owner.toString),
            ("body_fingerprint", toJson ((hash declaration.value).toNat)),
            ("body", toJson renderedBody)]
          logInfo m!"FINITE_WEIGHTED_BOUNDARY_CONTRACT {contractRow.compress}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive finite weighted boundary axiom in {name}: {axiomName}"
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
      logInfo m!"FINITE_WEIGHTED_BOUNDARY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"FINITE_WEIGHTED_BOUNDARY_ORIGIN {summary.compress}"
