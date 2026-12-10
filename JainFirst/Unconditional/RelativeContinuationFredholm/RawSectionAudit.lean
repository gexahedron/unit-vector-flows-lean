module

public import JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
import all JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
import Lean

/-! Exhaustive actual-origin audit of the literal retained state derivative.
Includes every public, private and generated declaration and recursively checks
only the standard three axioms. Required heads, kinds, and full elaborated types
are emitted for independent contract review. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def relativeRawSectionAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => relativeRawSectionAuditEraseIndent f
  | .append f g =>
      .append (relativeRawSectionAuditEraseIndent f) (relativeRawSectionAuditEraseIndent g)
  | .group f behavior => .group (relativeRawSectionAuditEraseIndent f) behavior
  | .tag n f => .tag n (relativeRawSectionAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.RelativeContinuationFredholm.RawSection, #[
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePrincipal, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePotential, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateSection, "definition"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateSection_hasFDerivAt, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePrincipal_smooth, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePotential_readout, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.statePotential_smooth, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.exists_stateCoefficient_bound, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator_ae, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.exists_exactStateOperator, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationFredholm.SpatialCoefficients.stateOperator_isFredholm_of_signedEnds, "theorem")])]
  unless scopes.size == 1 do
    throwError "Raw section must audit exactly one implementation origin"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeContinuationFredholm." then
      unless owners.contains imp.module do
        throwError m!"Imported raw section source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated raw section origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing raw section implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Raw section origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Raw section origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty raw section actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated raw section required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported raw section public head: {name}"
      if isPrivateName name then
        throwError m!"Required raw section head is private: {name}"
      unless names.contains name do
        throwError m!"Required raw section head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing raw section declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating raw section declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive raw section axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((relativeRawSectionAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"RELATIVE_RAW_SECTION_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"RELATIVE_RAW_SECTION_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 12 do
    throwError "Raw section must audit exactly 12 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_RAW_SECTION_SUMMARY {summary.compress}"
