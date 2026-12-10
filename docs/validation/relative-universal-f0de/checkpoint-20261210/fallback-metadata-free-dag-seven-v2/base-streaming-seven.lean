module

public import JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections
public import JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative
public import JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity
public import JainFirst.Unconditional.RelativeContinuationUniversal.Section
public import JainFirst.Unconditional.RelativeContinuationUniversal.Actual
public import JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm
public import JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import all JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections
import all JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative
import all JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity
import all JainFirst.Unconditional.RelativeContinuationUniversal.Section
import all JainFirst.Unconditional.RelativeContinuationUniversal.Actual
import all JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm
import all JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import Lean

/-!
# Actual-origin audit for relative continuation universal surjectivity

The retained packet constructor's full kernel type and the literal section's
full elaborated definition body are mandatory checked payloads. They supplement
the twenty-four required public heads without replacing any actual-origin or
recursive-axiom check.

Every declaration originating in the owned implementation modules is checked,
including private helpers and generated declarations. Required public heads
are checked for their actual origin and declaration kind. Their full kernel
types and the recursive axiom dependencies of every owned declaration are
emitted as machine-readable evidence. Only Lean's three standard foundational
axioms are permitted; in particular, `sorryAx` cannot pass this audit.
-/

open Lean Elab Command

/-- Flush each complete record directly instead of retaining all large kernel
types in the command's message log. The payloads and acceptance checks are
unchanged; phase records identify a resource failure without granting acceptance. -/
private def relativeUniversalAuditEmit (tag : String) (payload : Json) : CommandElabM Unit := do
  liftIO do
    let out ← IO.getStderr
    out.putStrLn ("RELATIVE_CONTINUATION_UNIVERSAL_" ++ tag ++ " " ++ payload.compress)
    out.flush

/-- Retain every representation fragment without pretty-printer indentation. -/
private def relativeUniversalAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => relativeUniversalAuditEraseIndent f
  | .append f g =>
      .append (relativeUniversalAuditEraseIndent f) (relativeUniversalAuditEraseIndent g)
  | .group f behavior => .group (relativeUniversalAuditEraseIndent f) behavior
  | .tag n f => .tag n (relativeUniversalAuditEraseIndent f)

-- This preceding command changes the runner's incoming capture option. Standard
-- output is always buffered per command; uncaptured standard error reaches the
-- unchanged strict checker's combined output log immediately.
set_option stderrAsMessages false

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.isCompact_translatedDirectionSupport, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport_subset_strip, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.mem_translatedDirectionSupport_of_core, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.effectiveDirection_eq_zero_off_support, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_effectiveHamiltonianDirection_mem_closure_range, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative, #[
      (`JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_apply_of_affine_line, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_parameter_line, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_residual_parameter_line, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_neckGauge_relativeDirection, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.differentiableAt_neckGaugeResidual_of_coefficients, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout_of_spatialCoefficients, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_relativeContinuation_derivative, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_of_relative, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_fderiv_of_relative, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.Section, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.moving_section_surjective_of_fredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.Actual, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_fredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.isFredholm_of_coprod_finiteDimensional, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_geometricFredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket, "inductive"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.section_onto_of_geometricFredholm, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_retained_coefficientPacket_native_and_conditionalOnto, "theorem")])]
  unless scopes.size == 7 do
    throwError "Relative continuation universal audit must cover exactly 7 implementation origins"
  let supplementalTypes : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.mk,
      `JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients, "constructor")]
  let definitionBodies : Array (Name × Name) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap,
      `JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients)]
  unless supplementalTypes.size == 1 && definitionBodies.size == 1 do
    throwError "Relative continuation universal audit must require exactly one supplemental type and one definition body"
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
  relativeUniversalAuditEmit "PHASE" (Json.mkObj [("phase", toJson "inventory")])
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  relativeUniversalAuditEmit "PHASE" (Json.mkObj [("phase", toJson "inventory_complete")])
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeContinuationUniversal." then
      unless owners.contains imp.module do
        throwError m!"Imported relative continuation universal source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Incomplete relative continuation universal public-head inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated relative continuation universal origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing relative continuation universal implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Relative continuation universal origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Relative continuation universal origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty relative continuation universal actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated relative continuation universal required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported relative continuation universal public head: {name}"
      if isPrivateName name then
        throwError m!"Required relative continuation universal head is private: {name}"
      unless names.contains name do
        throwError m!"Required relative continuation universal head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing relative continuation universal declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating relative continuation universal declaration info: {name}"
      relativeUniversalAuditEmit "PHASE" (Json.mkObj [
        ("phase", toJson "axioms"),
        ("module", toJson owner.toString),
        ("name", toJson name.toString)])
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive relative continuation universal axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      if requiredNames.contains name then
        relativeUniversalAuditEmit "PHASE" (Json.mkObj [
          ("phase", toJson "kernel_type"),
          ("module", toJson owner.toString),
          ("name", toJson name.toString)])
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then
          toJson ((relativeUniversalAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      relativeUniversalAuditEmit "AXIOMS" row
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    relativeUniversalAuditEmit "ORIGIN" originSummary
  unless checkedPublic.size == 24 do
    throwError "Relative continuation universal audit must cover exactly 24 required public heads"
  let mut checkedSupplementalTypes : Array Name := #[]
  for (name, owner, expectedKind) in supplementalTypes do
    if checkedSupplementalTypes.contains name then
      throwError m!"Repeated relative continuation universal supplemental type: {name}"
    if checkedPublic.contains name then
      throwError m!"Supplemental relative continuation universal type duplicates a required head: {name}"
    unless checkedOwners.contains owner do
      throwError m!"Supplemental relative continuation universal type has an unchecked owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported relative continuation universal supplemental type: {name}"
    if isPrivateName name then
      throwError m!"Supplemental relative continuation universal type is private: {name}"
    unless (namesByOrigin.getD owner #[]).contains name do
      throwError m!"Supplemental relative continuation universal type has the wrong actual owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing relative continuation universal supplemental declaration info: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Wrong supplemental declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Relative continuation universal supplemental type is open: {name}"
    relativeUniversalAuditEmit "PHASE" (Json.mkObj [
      ("phase", toJson "supplemental_type"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson false),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type", toJson ((relativeUniversalAuditEraseIndent (repr info.type)).pretty))]
    relativeUniversalAuditEmit "SUPPLEMENTAL_TYPE" row
    checkedSupplementalTypes := checkedSupplementalTypes.push name
  let mut checkedDefinitionBodies : Array Name := #[]
  for (name, owner) in definitionBodies do
    if checkedDefinitionBodies.contains name then
      throwError m!"Repeated relative continuation universal definition body: {name}"
    unless checkedPublic.contains name do
      throwError m!"Expanded relative continuation universal definition lacks a checked required head: {name}"
    unless checkedOwners.contains owner do
      throwError m!"Expanded relative continuation universal definition has an unchecked owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported relative continuation universal definition body: {name}"
    if isPrivateName name then
      throwError m!"Expanded relative continuation universal definition is private: {name}"
    unless (namesByOrigin.getD owner #[]).contains name do
      throwError m!"Expanded relative continuation universal definition has the wrong actual owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing relative continuation universal definition declaration info: {name}"
    let body ← match info with
      | .defnInfo d => pure d.value
      | _ => throwError m!"Expanded relative continuation universal head is not a definition: {name}"
    if body.hasMVar || body.hasFVar || body.hasLooseBVars then
      throwError m!"Relative continuation universal definition body is open: {name}"
    relativeUniversalAuditEmit "PHASE" (Json.mkObj [
      ("phase", toJson "definition_body"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson true),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("body", toJson ((relativeUniversalAuditEraseIndent (repr body)).pretty))]
    relativeUniversalAuditEmit "DEFINITION_BODY" row
    checkedDefinitionBodies := checkedDefinitionBodies.push name
  unless checkedSupplementalTypes.size == 1 && checkedDefinitionBodies.size == 1 do
    throwError "Relative continuation universal audit did not emit its mandatory supplemental type and definition body"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("supplemental_types", toJson checkedSupplementalTypes.size),
    ("definition_bodies", toJson checkedDefinitionBodies.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  relativeUniversalAuditEmit "SUMMARY" summary

