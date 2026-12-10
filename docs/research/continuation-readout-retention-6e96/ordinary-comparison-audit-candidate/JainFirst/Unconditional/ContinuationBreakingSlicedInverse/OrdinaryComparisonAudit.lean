module

public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap
import all JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingBoundary
import all JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingBoundary
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip
import all JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryTrace
import all JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryTrace
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
import Lean

/-!
# Prospective audit of the ordinary comparison geometry

UNCOMPILED SOURCE-ONLY DESIGN. This audit has not been executed and does not
activate a production contribution. The five implementation owners are the
growing overlap, closed boundary values, complete ordinary half-strip,
initial recovery with both trace certificates, and exact central cutoffs.
Their immutable source identities are recorded in AUDIT-INVENTORY.json.

The explicit contracts are forty-five public theorem types, six public
definition types and actual bodies, and thirteen private helper theorem
types at their own module origins. There are no explicit structure or
private definition contracts. Local instances and every other generated
or private declaration remain in the exhaustive actual-origin traversal;
the actual declaration counts are not predicted from source commands.

Ownership uses Lean's module-origin table, never namespace prefixes.
Recursive axioms are restricted to propext, Classical.choice and
Quot.sound. Types, all available stored bodies and recursor rule right-hand
sides must be closed. Axioms, unsafe/partial declarations and incomplete
full-contract rendering are rejected. Every printed contract must occur
in the exhaustive origin scan.

From kindOf onward, the control flow is the source-reviewed 5e92bea3
ordinary splice checker with diagnostic text and record tags renamed.
The private contract resolver retains the corrected helperMatches binder.
This candidate does not import or promote the earlier growing audit.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap,
    `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingBoundary,
    `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip,
    `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryTrace,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_negative_ordinaryAmbientDifference_growingOverlap, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_positive_ordinaryAmbientDifference_growingOverlap, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_negative_ordinaryAmbientDifference_growingClosedValue, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingBoundary, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_positive_ordinaryAmbientDifference_growingClosedValue, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingBoundary, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_negative_ordinaryAmbientDifference_halfStrip, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_positive_ordinaryAmbientDifference_halfStrip, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exists_originalOrdinary_regionalRecovery_withTrace, `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryTrace, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeWeight, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeOrdinaryGuard, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeCentralGuard, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positiveWeight, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positiveOrdinaryGuard, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positiveCentralGuard, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeWeight_eq_one, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeWeight_eq_zero, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeOrdinaryGuard_eq_one, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeOrdinaryGuard_eq_zero, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeCentralGuard_eq_zero, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeCentralGuard_eq_one, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_mem_Icc, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_mem_Icc, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_guards_eq_one_of_nonzero, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_guard_products, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_partition, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_guard_products, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_partition, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_tsupport, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_tsupport, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_support_domains, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_support_domains, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.contDiff_negative, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.contDiff_positive, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.abs_deriv_negative_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.abs_deriv_positive_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_derivative_tsupport, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_derivative_tsupport, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.tsupport_longitudinal_subset, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.contDiff_longitudinal, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.norm_fderiv_longitudinal_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_guards_eq_one_on_tsupport, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_guards_eq_one_on_tsupport, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_strip_support_domains, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_strip_support_domains, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_splice_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_splice_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_phase_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_phase_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_original_phase_support_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_original_phase_support_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_phase_strict_ordinary_domain, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positive_phase_strict_ordinary_domain, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem")]
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeWeight,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeOrdinaryGuard,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negativeCentralGuard,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positiveWeight,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positiveOrdinaryGuard,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.positiveCentralGuard]
  let requiredPrivate : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPreglueResidual.growing_firstJet_sub_le, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.growing_exp_quarter_le, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.growing_exp_half_le, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.growing_stripMap_continuous, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingBoundary, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.growing_norm_bound_on_closedStrip, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingBoundary, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.halfstrip_stripMap_continuous, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.halfstrip_norm_bound_on_closedStrip, `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.contDiff_shifted_neck, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.abs_deriv_shifted_neck_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.deriv_complement, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.deriv_reflection, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.tsupport_deriv_subset_of_plateaus, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs.negative_plateau_of_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs, "theorem")]

  unless owners.size == 5 && required.size == 51 && contractDefinitions.size == 6 &&
      requiredPrivate.size == 13 &&
      (required.filter (fun row ↦ row.2.2 == "theorem")).size == 45 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 6 &&
      (requiredPrivate.filter (fun row ↦ row.2.2 == "theorem")).size == 13 do
    throwError "Ordinary comparison prospective source inventory changed"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let checkClosed : Name → String → Expr → CommandElabM Unit := fun name part e ↦ do
    if e.hasMVar || e.hasFVar || e.hasLooseBVars then
      throwError m!"Open ordinary comparison {part}: {name}"
  let renderExpr : Name → String → Expr → CommandElabM String := fun name part e ↦ do
    checkClosed name part e
    let rendered ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (1000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr e).pretty (width := 1000000)
    if rendered.contains '⋯' || rendered.contains '…' then
      throwError m!"Incomplete ordinary comparison {part} rendering: {name}"
    if (rendered.splitOn "...").length > 1 then
      throwError m!"Incomplete ordinary comparison {part} rendering: {name}"
    return rendered
  let checkedInfo : Name → Name → String → Bool → CommandElabM ConstantInfo :=
      fun name owner expectedKind requirePublic ↦ do
    unless owners.contains owner do
      throwError m!"Ordinary comparison contract has an unknown owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Ordinary comparison contract is absent: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Ordinary comparison contract has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Ordinary comparison contract has the wrong actual owner: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Ordinary comparison contract has the wrong declaration kind: {name}"
    if requirePublic then
      unless publicEnv.contains name && !(isPrivateName name) do
        throwError m!"Ordinary comparison contract is not a public head: {name}"
    checkClosed name "type" info.type
    return info
  let emitType : String → Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun tag name owner info extra ↦ do
    let renderedType ← renderExpr name "type" info.type
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType)] ++ extra)
    logInfo m!"ORDINARY_COMPARISON_{tag} {row.compress}"
  let emitBody : Name → Name → ConstantInfo → List (String × Json) → CommandElabM Unit :=
      fun name owner info extra ↦ do
    let .defnInfo declaration := info
      | throwError m!"Ordinary comparison body contract is not a definition: {name}"
    let renderedBody ← renderExpr name "definition body" declaration.value
    let row := Json.mkObj ([
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)] ++ extra)
    logInfo m!"ORDINARY_COMPARISON_CONTRACT {row.compress}"

  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary comparison implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary comparison implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary comparison owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary comparison owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Ordinary comparison owner lacks required public heads: {owner}"
  -- Exact direct-import allowlist, not a namespace-based origin test.
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected direct import in the five-owner ordinary comparison audit: {imp.module}"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Ordinary comparison public body contract is absent from inventory: {contractName}"
  -- One pass over all imported constants, grouped by the compiler's origin.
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

  let mut seenRequired : Array Name := #[]
  let mut printedPublicBodies : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate ordinary comparison required public head: {name}"
    seenRequired := seenRequired.push name
    let info ← checkedInfo name owner expectedKind true
    emitType "PUBLIC" name owner info []
    if contractDefinitions.contains name then
      emitBody name owner info []
      printedPublicBodies := printedPublicBodies.push name
  unless printedPublicBodies.size == contractDefinitions.size do
    throwError "Incomplete or duplicated ordinary comparison public body inventory"

  let mut seenPrivateUsers : Array Name := #[]
  let mut resolvedPrivate : Array Name := #[]
  -- Each private contract is resolved ONLY inside its own actual-owner bucket.
  for (userName, owner, expectedKind) in requiredPrivate do
    if seenPrivateUsers.contains userName then
      throwError m!"Duplicate ordinary comparison private contract: {userName}"
    seenPrivateUsers := seenPrivateUsers.push userName
    unless owners.contains owner do
      throwError m!"Ordinary comparison private contract has an unknown owner: {userName}"
    let helperMatches := (namesByOrigin.getD owner #[]).filter
      (fun name ↦ privateToUserName? name == some userName)
    unless helperMatches.size == 1 do
      throwError m!"Missing or ambiguous ordinary comparison private contract at its own origin: {userName}"
    let name := helperMatches[0]!
    let info ← checkedInfo name owner expectedKind false
    unless isPrivateName name do
      throwError m!"Ordinary comparison private contract is not private: {name}"
    resolvedPrivate := resolvedPrivate.push name
    emitType "PRIVATE" name owner info [("user_name", toJson userName.toString)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut allBodyCount := 0
  let mut allRuleCount := 0
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let modulePrivate := requiredPrivate.filter (fun row ↦ row.2.1 == owner)
    unless names.size >= moduleRequired.size + modulePrivate.size do
      throwError m!"Incomplete ordinary comparison actual-origin inventory: {owner}"
    let mut moduleAxioms : Array Name := #[]
    let mut moduleBodyCount := 0
    let mut moduleRuleCount := 0
    for name in names do
      if allNames.contains name then
        throwError m!"Ordinary comparison actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name
        | throwError m!"Ordinary comparison actual-origin constant disappeared: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in the ordinary comparison contribution: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial ordinary comparison declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        moduleBodyCount := moduleBodyCount + 1
        allBodyCount := allBodyCount + 1
      if kindOf info == "definition" || kindOf info == "theorem" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing ordinary comparison stored body under import-all: {name}"
      -- Recursor reduction rules are Expr payloads as well as their types.
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          moduleRuleCount := moduleRuleCount + 1
          allRuleCount := allRuleCount + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary comparison axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("required_private", toJson (resolvedPrivate.contains name)),
        ("required_structure_contract", toJson false),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("type_closed", toJson true),
        ("stored_body_checked", toJson value.isSome),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson (value.map (fun body ↦ (hash body).toNat))),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"ORDINARY_COMPARISON_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_private", toJson modulePrivate.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_structures", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("public_definition_bodies", toJson ((printedPublicBodies.filter names.contains).size)),
      ("private_definition_bodies", toJson (0 : Nat)),
      ("structure_contracts", toJson (0 : Nat)),
      ("stored_bodies_checked", toJson moduleBodyCount),
      ("recursor_rules_checked", toJson moduleRuleCount),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ORDINARY_COMPARISON_ORIGIN {summary.compress}"
  for name in seenRequired ++ resolvedPrivate do
    unless allNames.contains name do
      throwError m!"Ordinary comparison printed contract was omitted from the exhaustive scan: {name}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_private", toJson requiredPrivate.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson contractDefinitions.size),
    ("required_structures", toJson (0 : Nat)),
    ("structure_constructors", toJson (0 : Nat)),
    ("direct_structure_fields", toJson (0 : Nat)),
    ("public_definition_bodies", toJson printedPublicBodies.size),
    ("private_definition_bodies", toJson (0 : Nat)),
    ("stored_bodies_checked", toJson allBodyCount),
    ("recursor_rules_checked", toJson allRuleCount),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_COMPARISON_TOTAL {summary.compress}"
