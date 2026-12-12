module

public import JainFirst.Validation.CompactIdentitySameRetainedSection
import all JainFirst.Validation.CompactIdentitySameRetainedSection
public import JainFirst.Validation.CompactIdentitySelectedRows
import all JainFirst.Validation.CompactIdentitySelectedRows
public import JainFirst.Validation.CompactIdentityStationaryFrame
import all JainFirst.Validation.CompactIdentityStationaryFrame
public import JainFirst.Validation.CompactIdentityStationaryTube
import all JainFirst.Validation.CompactIdentityStationaryTube
public import JainFirst.Validation.CompactIdentityNativeSymbol
import all JainFirst.Validation.CompactIdentityNativeSymbol
public import JainFirst.Validation.CompactIdentityStationaryNormalized
import all JainFirst.Validation.CompactIdentityStationaryNormalized
public import JainFirst.Validation.CompactIdentityStationaryIntertwine
import all JainFirst.Validation.CompactIdentityStationaryIntertwine
public import JainFirst.Validation.CompositionGrowingOfSignedInterval
import all JainFirst.Validation.CompositionGrowingOfSignedInterval
public import JainFirst.Validation.CompactFullStationaryFrozenMiddle
import all JainFirst.Validation.CompactFullStationaryFrozenMiddle
public import JainFirst.Validation.CompactIdentityFrozenMeasured
import all JainFirst.Validation.CompactIdentityFrozenMeasured
public import JainFirst.Validation.CompactIdentityStationaryTerminal
import all JainFirst.Validation.CompactIdentityStationaryTerminal
public import JainFirst.Validation.CompactIdentityAllRows
import all JainFirst.Validation.CompactIdentityAllRows
import Lean

/-! Strict all-origin audit for the twelve implementation modules of compact
identity-face regularity. The named contract checks supplement, rather than
replace, traversal of every actual declaration, including private and
compiler-generated declarations. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option maxHeartbeats 10000000

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.CompactIdentitySameRetainedSection,
    `JainFirst.Validation.CompactIdentitySelectedRows,
    `JainFirst.Validation.CompactIdentityStationaryFrame,
    `JainFirst.Validation.CompactIdentityStationaryTube,
    `JainFirst.Validation.CompactIdentityNativeSymbol,
    `JainFirst.Validation.CompactIdentityStationaryNormalized,
    `JainFirst.Validation.CompactIdentityStationaryIntertwine,
    `JainFirst.Validation.CompositionGrowingOfSignedInterval,
    `JainFirst.Validation.CompactFullStationaryFrozenMiddle,
    `JainFirst.Validation.CompactIdentityFrozenMeasured,
    `JainFirst.Validation.CompactIdentityStationaryTerminal,
    `JainFirst.Validation.CompactIdentityAllRows]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentityStrip,
      `JainFirst.Validation.CompactIdentitySameRetainedSection, "definition"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_derivative_surjective,
      `JainFirst.Validation.CompactIdentitySameRetainedSection, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.selectedCompactIdentity_derivative_surjective_nonstationary,
      `JainFirst.Validation.CompactIdentitySelectedRows, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.ordinaryCompactIdentity_derivative_surjective,
      `JainFirst.Validation.CompactIdentitySelectedRows, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_stationary_map_eq_input,
      `JainFirst.Validation.CompactIdentityStationaryFrame, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_heldFrame_firstJetBound,
      `JainFirst.Validation.CompactIdentityStationaryFrame, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_clockFrozenFrame,
      `JainFirst.Validation.CompactIdentityStationaryFrame, "definition"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_clockFrozenFrame_firstJetBound,
      `JainFirst.Validation.CompactIdentityStationaryFrame, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_clockFrozenFrame_completed_source,
      `JainFirst.Validation.CompactIdentityStationaryFrame, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_clockFrozenCompactTube,
      `JainFirst.Validation.CompactIdentityStationaryTube, "definition"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_clockFrozenPlanes_eq_original_anchor,
      `JainFirst.Validation.CompactIdentityStationaryTube, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.exists_compactIdentity_clockFrozenWeightedTube,
      `JainFirst.Validation.CompactIdentityStationaryTube, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_shiftedPairResidual_zero,
      `JainFirst.Validation.CompactIdentityNativeSymbol, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_linearization_shiftedPairFirstJet_ae,
      `JainFirst.Validation.CompactIdentityNativeSymbol, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_clockFrozen_normalizedEnd,
      `JainFirst.Validation.CompactIdentityStationaryNormalized, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_clockFrozen_shiftedPairFirstJet,
      `JainFirst.Validation.CompactIdentityStationaryIntertwine, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.isInvertible_weightChart_iff,
      `JainFirst.Validation.CompositionGrowingOfSignedInterval, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.isInvertible_of_closure_and_lower,
      `JainFirst.Validation.CompositionGrowingOfSignedInterval, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.growing_norm_le_two_directional,
      `JainFirst.Validation.CompositionGrowingOfSignedInterval, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.growing_lower_of_two_directional,
      `JainFirst.Validation.CompositionGrowingOfSignedInterval, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.growing_isInvertible_of_directional_interval,
      `JainFirst.Validation.CompositionGrowingOfSignedInterval, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.NormalizedEndAttachment.full_stationary_original_middle,
      `JainFirst.Validation.CompactFullStationaryFrozenMiddle, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.CompactRetainedEnd.exists_stationary_middle_of_signedResult,
      `JainFirst.Validation.CompactFullStationaryFrozenMiddle, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_frozenCoefficients_match_native,
      `JainFirst.Validation.CompactIdentityFrozenMeasured, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_frozenFirstJet_eq_timeSymbol,
      `JainFirst.Validation.CompactIdentityFrozenMeasured, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_frozenTimeSymbol_measured,
      `JainFirst.Validation.CompactIdentityFrozenMeasured, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.compactIdentity_derivative_surjective_stationary,
      `JainFirst.Validation.CompactIdentityStationaryTerminal, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.selectedCompactIdentity_derivative_surjective_all,
      `JainFirst.Validation.CompactIdentityAllRows, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.OriginalCompactIdentityLocalZerosAt,
      `JainFirst.Validation.CompactIdentityAllRows, "definition"),
    (`JainFirst.Unconditional.CompactIdentityFace.selectedCompactLocalZerosAt_identity_face,
      `JainFirst.Validation.CompactIdentityAllRows, "theorem"),
    (`JainFirst.Unconditional.CompactIdentityFace.ordinaryCompactLocalZerosAt_identity_face,
      `JainFirst.Validation.CompactIdentityAllRows, "theorem")]
  let printContracts : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationFredholm.growing_isInvertible_of_directional_interval,
    `JainFirst.Pairwise.NativeSelectedContinuationFredholm.NormalizedEndAttachment.full_stationary_original_middle,
    `JainFirst.Unconditional.CompactIdentityFace.compactIdentity_frozenFirstJet_eq_timeSymbol,
    `JainFirst.Unconditional.CompactIdentityFace.compactIdentity_frozenTimeSymbol_measured,
    `JainFirst.Unconditional.CompactIdentityFace.compactIdentity_derivative_surjective_stationary,
    `JainFirst.Unconditional.CompactIdentityFace.selectedCompactIdentity_derivative_surjective_all,
    `JainFirst.Unconditional.CompactIdentityFace.selectedCompactLocalZerosAt_identity_face,
    `JainFirst.Unconditional.CompactIdentityFace.ordinaryCompactLocalZerosAt_identity_face]
  let defCount := (required.filter (fun r ↦ r.2.2 == "definition")).size
  let thmCount := (required.filter (fun r ↦ r.2.2 == "theorem")).size
  unless owners.size == 12 && required.size == 31 && defCount == 4 && thmCount == 27 &&
      printContracts.size == 8 do
    throwError "Wrong compact identity-face authored inventory"
  for owner in owners do
    unless full.header.moduleNames.contains owner &&
        (env.imports.any fun i ↦ i.module == owner && i.isExported) &&
        (env.imports.any fun i ↦ i.module == owner && i.importAll) do
      throwError m!"Missing direct public or import-all view of {owner}"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let originOf (name : Name) : Option Name :=
    (full.getModuleIdxFor? name).map (fun idx ↦ full.header.moduleNames[idx.toNat]!)
  let closed (e : Expr) : Bool :=
    !(e.hasMVar || e.hasFVar || e.hasLooseBVars)
  let mut seen : Array Name := #[]
  for (name, owner, kind) in required do
    let some info := full.find? name
      | throwError m!"Missing compact identity-face declaration: {name}"
    unless originOf name == some owner && exported.contains name && !isPrivateName name &&
        !seen.contains name && kindOf info == kind && closed info.type do
      throwError m!"Wrong origin, visibility, closure, kind or duplicate contract: {name}"
    seen := seen.push name
    if printContracts.contains name then
      let rendered ← liftTermElabM do
        withOptions (fun o ↦ (((o.setBool `pp.deepTerms true).setBool
          `pp.proofs true).setBool `pp.funBinderTypes true).set `pp.maxSteps (1000000 : Nat)) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if rendered.contains '⋯' then
        throwError m!"Incomplete compact identity-face type print: {name}"
      logInfo m!"COMPACT_IDENTITY_357_CONTRACT {name} {rendered}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match originOf name with
    | some owner => if owners.contains owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  unless seen.all (fun name ↦ names.contains name) &&
      printContracts.all (fun name ↦ seen.contains name) do
    throwError "A required compact identity-face head escaped the exact-origin traversal"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut union : Array Name := #[]
  for owner in owners do
    let actual := names.filter (fun name ↦ originOf name == some owner)
    if actual.isEmpty then
      throwError m!"Empty compact identity-face origin: {owner}"
    for name in actual do
      let some info := full.find? name
        | throwError m!"Missing enumerated compact identity-face declaration: {name}"
      if kindOf info == "axiom" || !(closed info.type) then
        throwError m!"Axiom or open elaborated type in compact identity-face origin: {name}"
      let value : Option Expr := match info with
        | .defnInfo v => some v.value
        | .thmInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      if let some v := value then
        unless closed v do
          throwError m!"Open elaborated value in compact identity-face origin: {name}"
      let axioms ← collectAxioms name
      unless axioms.all (fun ax ↦ allowed.contains ax) do
        throwError m!"Unexpected recursive compact identity-face axiom in {name}: {axioms}"
      for ax in axioms do
        unless union.contains ax do
          union := union.push ax
      let row := Json.mkObj [
        ("name", toJson name.toString), ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)), ("required", toJson (seen.contains name)),
        ("private", toJson (isPrivateName name)), ("exported", toJson (exported.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"COMPACT_IDENTITY_357_ORIGIN {row.compress}"
    logInfo m!"COMPACT_IDENTITY_357_OWNER {owner} actual={actual.size} private={(actual.filter isPrivateName).size}"
  unless union.size == allowed.size && allowed.all (fun ax ↦ union.contains ax) do
    throwError m!"Wrong recursive compact identity-face axiom union: {union}"
  logInfo m!"COMPACT_IDENTITY_357_AXIOM_UNION {union.qsort Name.quickLt}"
  logInfo m!"COMPACT_IDENTITY_357_AUDIT_PASS owners={owners.size} required={seen.size} definitions={defCount} theorems={thmCount} actual={names.size} private={(names.filter isPrivateName).size}"
