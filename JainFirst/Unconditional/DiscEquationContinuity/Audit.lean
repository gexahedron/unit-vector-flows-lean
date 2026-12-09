module

public import JainFirst.Unconditional.DiscEquationContinuity.Readers
public import JainFirst.Unconditional.DiscEquationContinuity.Generic
public import JainFirst.Unconditional.DiscEquationContinuity.OrdinaryBackground
public import JainFirst.Unconditional.DiscEquationContinuity.OrdinaryModel
public import JainFirst.Unconditional.DiscEquationContinuity.Ordinary
public import JainFirst.Unconditional.DiscEquationContinuity.TrineData
public import JainFirst.Unconditional.DiscEquationContinuity.TrineLiteral
public import JainFirst.Unconditional.DiscEquationContinuity.Trine
public import JainFirst.Unconditional.DiscEquationContinuity.Main
import all JainFirst.Unconditional.DiscEquationContinuity.Readers
import all JainFirst.Unconditional.DiscEquationContinuity.Generic
import all JainFirst.Unconditional.DiscEquationContinuity.OrdinaryBackground
import all JainFirst.Unconditional.DiscEquationContinuity.OrdinaryModel
import all JainFirst.Unconditional.DiscEquationContinuity.Ordinary
import all JainFirst.Unconditional.DiscEquationContinuity.TrineData
import all JainFirst.Unconditional.DiscEquationContinuity.TrineLiteral
import all JainFirst.Unconditional.DiscEquationContinuity.Trine
import all JainFirst.Unconditional.DiscEquationContinuity.Main
import Lean

/-! Exhaustive actual-origin audit, including private and generated declarations.
All public heads are checked for origin and kind; recursive axioms are
restricted to propext, Classical.choice and Quot.sound. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscEquationContinuity.Readers, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.rawReader, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.dsReader, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.dtReader, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.d0Reader, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.valueReader, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.continuous_rawReader, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.continuous_readers, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.readers_ae, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.valueReader_eq, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.flatEquation, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.pulledEquation, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.pulledEquation_eq_flat, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.Generic, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.UniformStateC1On, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.UniformStateC1On.continuousOn_fderiv_zero, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.UniformStateC1On.mono, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.UniformStateC1On.postcomp_isometry, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_uniformC1_of_restoredModel, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.OrdinaryBackground, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.ordinaryFlatCentre, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.continuous_ordinaryFlatCentre_Icc, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_ordinary_local_coefficient_data, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.OrdinaryModel, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.ordinaryParameter, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.continuous_ordinaryParameter, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.ordinaryParameter_zero_mem, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.ordinaryFlatEquation_ae, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.ordinaryFlatEquation_eq_model, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.Ordinary, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_ordinary_flat_uniformC1, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_ordinary_uniformC1, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_ordinary_closed_uniformC1, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.TrineData, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.trineFixedCoefficients_contDiff, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.trineFlatOffset, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.continuous_trineFlatOffset_Icc, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.trineFlatEquation_ae, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_trineLocalCoefficientData, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.TrineLiteral, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.trineRestoredParameter, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.continuous_trineRestoredParameter, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.trineEquation_eq_banach, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.Trine, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_trineUniformC1Flat, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.exists_trineUniformC1, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.trinePulledEquation_zero, "theorem")]),
    (`JainFirst.Unconditional.DiscEquationContinuity.Main, #[
      (`JainFirst.Unconditional.DiscEquationContinuity.LocalC1Equation, "definition"),
      (`JainFirst.Unconditional.DiscEquationContinuity.pulledEquation_zero, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.ordinary_localC1, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.trine_localC1, "theorem"),
      (`JainFirst.Unconditional.DiscEquationContinuity.original_disc_equation_continuity, "theorem")])]
  unless scopes.size == 9 do
    throwError "Disc-equation continuity must audit exactly 9 implementation origins"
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
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscEquationContinuity." then
      unless owners.contains imp.module do
        throwError m!"Imported disc-equation continuity source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated disc-equation continuity origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc-equation continuity implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc-face coordinate origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc-face coordinate origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc-equation continuity actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc-equation continuity required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc-equation continuity public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc-equation continuity head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc-equation continuity head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc-equation continuity declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc-equation continuity declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc-equation continuity axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_EQUATION_CONTINUITY_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_EQUATION_CONTINUITY_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 44 do
    throwError "Disc-equation continuity must audit exactly 44 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_EQUATION_CONTINUITY_SUMMARY {summary.compress}"
