module

public import JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryCentre
public import JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry
public import JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy
public import JainFirst.Unconditional.DiscFiniteEnergy.Family
public import JainFirst.Unconditional.DiscFiniteEnergy.Consumer
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy
import all JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryCentre
import all JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry
import all JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy
import all JainFirst.Unconditional.DiscFiniteEnergy.Family
import all JainFirst.Unconditional.DiscFiniteEnergy.Consumer
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy
import Lean

/-! Exhaustive actual-origin and recursive Std3 audit.
Every implementation origin, including private and generated declarations,
is inspected. Public heads must be exported by the correct original module.
Compiler/audit success does not replace independent original-contract review. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryCentre,
    `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry,
    `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy,
    `JainFirst.Unconditional.DiscFiniteEnergy.Family,
    `JainFirst.Unconditional.DiscFiniteEnergy.Consumer,
    `JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinary_preglue_longitudinal_memLp_two, `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryCentre, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinary_tube_ambient_readback, `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinary_tube_full_coefficientDomain, `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinary_tube_value_smooth_of_physicalSmooth, `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinary_native_longitudinal_memLp_two, `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinary_measured_longitudinal_memLp_two, `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinary_measured_finiteEnergy, `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryState, `JainFirst.Unconditional.DiscFiniteEnergy.Family, "definition"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.TrineState, `JainFirst.Unconditional.DiscFiniteEnergy.Family, "definition"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryStateFamily, `JainFirst.Unconditional.DiscFiniteEnergy.Family, "definition"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.TrineStateFamily, `JainFirst.Unconditional.DiscFiniteEnergy.Family, "definition"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.ordinaryFamily_finiteEnergy, `JainFirst.Unconditional.DiscFiniteEnergy.Consumer, "theorem"),
    (`JainFirst.Unconditional.DiscFiniteEnergy.trineFamily_finiteEnergy, `JainFirst.Unconditional.DiscFiniteEnergy.Consumer, "theorem"),
    (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_finite_energy, `JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy, "theorem")]
  unless owners.size == 6 && required.size == 14 do
    throwError "Disc finite-energy implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryState,
    `JainFirst.Unconditional.DiscFiniteEnergy.TrineState,
    `JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryStateFamily,
    `JainFirst.Unconditional.DiscFiniteEnergy.TrineStateFamily]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Disc finite-energy contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate disc-finite-energy implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc-finite-energy implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc-finite-energy owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc-finite-energy owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Disc-finite-energy owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscFiniteEnergy." then
      unless owners.contains imp.module do
        throwError m!"Imported disc-finite-energy source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate disc-finite-energy required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required disc-finite-energy head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported disc-finite-energy public head: {name}"
    if isPrivateName name then
      throwError m!"Required disc-finite-energy public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required disc-finite-energy head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required disc-finite-energy head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required disc-finite-energy head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required disc-finite-energy head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required disc-finite-energy head has an open elaborated type: {name}"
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
      if renderedType.contains '⋯' then
        throwError m!"Incomplete disc-finite-energy public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"DISC_FINITE_ENERGY_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Disc finite-energy contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Disc finite-energy contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete disc finite-energy contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"DISC_FINITE_ENERGY_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Disc-finite-energy actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Disc-finite-energy actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc-finite-energy axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"DISC_FINITE_ENERGY_AXIOMS {row.compress}"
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
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"DISC_FINITE_ENERGY_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_FINITE_ENERGY_TOTAL {summary.compress}"
