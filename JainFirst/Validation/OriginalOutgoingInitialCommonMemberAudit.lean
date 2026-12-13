module

public import JainFirst.Validation.OriginalCompactOutgoingUpperSpectral
import all JainFirst.Validation.OriginalCompactOutgoingUpperSpectral
public import JainFirst.Validation.OriginalCompactOutgoingUpperJets
import all JainFirst.Validation.OriginalCompactOutgoingUpperJets
public import JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint
import all JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint
public import JainFirst.Validation.OriginalOutgoingInitialCommonMember
import all JainFirst.Validation.OriginalOutgoingInitialCommonMember
import Lean

/-! Standalone actual-origin audit of the four fixed-member selection proof modules.
Closed type/body and recursive axiom checks include all private, generated
and implementation declarations. This audit is not a blueprint status claim. -/

set_option maxHeartbeats 8000000

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.OriginalCompactOutgoingUpperSpectral,
    `JainFirst.Validation.OriginalCompactOutgoingUpperJets,
    `JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint,
    `JainFirst.Validation.OriginalOutgoingInitialCommonMember]
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.endSpectralRealization_upperFrameData,
      `JainFirst.Validation.OriginalCompactOutgoingUpperSpectral, true),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.inverse_final_on_upper,
      `JainFirst.Validation.OriginalCompactOutgoingUpperJets, true),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.upperFrameData_endJets_of_ordinary_witness,
      `JainFirst.Validation.OriginalCompactOutgoingUpperJets, true),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_brane,
      `JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint, true),
    (`JainFirst.Validation.OriginalCompactOutgoingUpper.outgoing_upper_spectra_and_jets,
      `JainFirst.Validation.OriginalCompactOutgoingUpperEndpoint, true),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.outgoingFixedMemberImage,
      `JainFirst.Validation.OriginalOutgoingInitialCommonMember, false),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OutgoingFixedFamilyRegularWithReadout,
      `JainFirst.Validation.OriginalOutgoingInitialCommonMember, false),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_outgoing_fixedMembersWithReadout,
      `JainFirst.Validation.OriginalOutgoingInitialCommonMember, true),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_oneInitialMember_for_paperContinuations_and_outgoing_mem_ball,
      `JainFirst.Validation.OriginalOutgoingInitialCommonMember, true)]
  unless owners.size == 4 && required.size == 9 && (required.filter (·.2.2)).size == 7 do
    throwError "Outgoing initial selector: required inventory mismatch"
  for owner in owners do
    unless full.header.moduleNames.contains owner &&
        env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
        env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Missing outgoing selector direct public/import-all owner: {owner}"
  for imp in env.imports do
    unless owners.contains imp.module || imp.module == `Lean || imp.module == `Init do
      throwError m!"Unexpected outgoing selector audit import: {imp.module}"
  let checkClosed : Name → String → Expr → CommandElabM Unit := fun name part expr ↦ do
    if expr.hasMVar || expr.hasFVar || expr.hasLooseBVars then
      throwError m!"Open outgoing selector {part}: {name}"
  let render : Name → String → Expr → CommandElabM String := fun name part expr ↦ do
    checkClosed name part expr
    let value ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (1000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr expr).pretty (width := 1000000)
    if value.contains '⋯' || value.contains '…' || (value.splitOn "...").length > 1 then
      throwError m!"Incomplete outgoing selector {part}: {name}"
    return value
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx =>
      if owners.contains full.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let mut requiredNames : Array Name := #[]
  for (name, owner, isTheorem) in required do
    if requiredNames.contains name then throwError m!"Duplicate outgoing selector public head: {name}"
    requiredNames := requiredNames.push name
    unless names.contains name && exported.contains name && !isPrivateName name do
      throwError m!"Missing exported outgoing selector head: {name}"
    let some idx := full.getModuleIdxFor? name
      | throwError m!"Missing outgoing selector origin: {name}"
    unless full.header.moduleNames[idx.toNat]! == owner do
      throwError m!"Wrong outgoing selector origin for {name}: expected {owner}"
    let some info := full.find? name
      | throwError m!"Missing outgoing selector definition or theorem: {name}"
    match info, isTheorem with
    | .thmInfo _, true => pure ()
    | .defnInfo _, false => pure ()
    | _, _ => throwError m!"Wrong outgoing selector declaration kind: {name}"
    let typ ← render name "public type" info.type
    let row := Json.mkObj [
      ("name", toJson name.toString), ("origin", toJson owner.toString),
      ("kind", toJson (kindOf info)), ("type", toJson typ)]
    logInfo m!"OUTGOING_INITIAL_CONTRACT {row.compress}"
    if !isTheorem then
      let some value := info.value? (allowOpaque := true)
        | throwError m!"Missing outgoing selector definition body: {name}"
      let body ← render name "public body" value
      let row := Json.mkObj [
        ("name", toJson name.toString), ("origin", toJson owner.toString), ("body", toJson body)]
      logInfo m!"OUTGOING_INITIAL_BODY {row.compress}"
  let privateHead := `JainFirst.Validation.OriginalCompactOutgoingUpper.tangentAt_upper
  let privateMatches := names.filter (fun name ↦ privateToUserName? name == some privateHead)
  unless privateMatches.size == 1 do
    throwError "Missing or ambiguous original private spectral tangent helper"
  let privateName := privateMatches[0]!
  let some privateIdx := full.getModuleIdxFor? privateName
    | throwError "Missing spectral tangent helper origin"
  unless isPrivateName privateName &&
      full.header.moduleNames[privateIdx.toNat]! == `JainFirst.Validation.OriginalCompactOutgoingUpperSpectral do
    throwError "Wrong original private spectral tangent helper origin"
  let some privateInfo := full.find? privateName
    | throwError "Missing spectral tangent helper"
  unless kindOf privateInfo == "theorem" do
    throwError "Wrong original private spectral tangent helper kind"
  let privateType ← render privateName "private helper type" privateInfo.type
  let home := full.header.moduleNames[privateIdx.toNat]!
  let privateRow := Json.mkObj [
    ("name", toJson privateName.toString), ("user_name", toJson privateHead.toString),
    ("origin", toJson home.toString), ("type", toJson privateType)]
  logInfo m!"OUTGOING_INITIAL_PRIVATE_CONTRACT {privateRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut actual : Array Name := #[]
  let mut observed : Array Name := #[]
  let mut allBodies := 0
  let mut allRules := 0
  for owner in owners do
    let originated := names.filter (fun name ↦ match full.getModuleIdxFor? name with
      | some idx => full.header.moduleNames[idx.toNat]! == owner
      | none => false)
    let publicCount := (required.filter (fun row ↦ row.2.1 == owner)).size
    unless publicCount > 0 && originated.size ≥ publicCount do
      throwError m!"Incomplete originated selector inventory: {owner}"
    let mut ownerAxioms : Array Name := #[]
    let mut bodies := 0
    let mut rules := 0
    for name in originated do
      if actual.contains name then throwError m!"Duplicate outgoing selector actual origin: {name}"
      actual := actual.push name
      let some info := full.find? name
        | throwError m!"Missing outgoing selector actual declaration: {name}"
      if kindOf info == "axiom" || info.isUnsafe || info.isPartial then
        throwError m!"Axiom, unsafe, or partial outgoing selector declaration: {name}"
      checkClosed name "actual-origin type" info.type
      let value := info.value? (allowOpaque := true)
      if let some body := value then
        checkClosed name "actual-origin stored body" body
        bodies := bodies + 1
      if kindOf info == "theorem" || kindOf info == "definition" || kindOf info == "opaque" then
        unless value.isSome do
          throwError m!"Missing outgoing selector stored body under import-all: {name}"
      if let .recInfo recursor := info then
        for rule in recursor.rules do
          checkClosed name "actual-origin recursor rule" rule.rhs
          rules := rules + 1
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected outgoing selector recursive axiom in {name}: {axiomName}"
        unless ownerAxioms.contains axiomName do
          ownerAxioms := ownerAxioms.push axiomName
        unless observed.contains axiomName do
          observed := observed.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString), ("origin", toJson owner.toString), ("kind", toJson (kindOf info)),
        ("required_public", toJson (requiredNames.contains name)),
        ("private", toJson (isPrivateName name)), ("exported", toJson (exported.contains name)),
        ("type_closed", toJson true), ("stored_body_checked", toJson value.isSome),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("body_fingerprint", toJson (value.map (fun body ↦ (hash body).toNat))),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"OUTGOING_INITIAL_AXIOMS {row.compress}"
    allBodies := allBodies + bodies
    allRules := allRules + rules
    let summary := Json.mkObj [
      ("origin", toJson owner.toString), ("declarations", toJson originated.size),
      ("required_public", toJson publicCount), ("private", toJson ((originated.filter isPrivateName).size)),
      ("stored_bodies_checked", toJson bodies), ("recursor_rules_checked", toJson rules),
      ("distinct_axioms", toJson ((ownerAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"OUTGOING_INITIAL_ORIGIN {summary.compress}"
  unless actual.size == names.size && names.all actual.contains && actual.contains privateName &&
      requiredNames.all actual.contains do
    throwError "Incomplete exhaustive outgoing selector declaration census"
  unless observed.size == allowed.size && allowed.all observed.contains do
    throwError "Outgoing selector recursive axiom union is not exactly Std3"
  let total := Json.mkObj [
    ("origins", toJson owners.size), ("declarations", toJson actual.size),
    ("required_public", toJson requiredNames.size), ("required_private", toJson 1),
    ("required_definitions", toJson 2), ("required_theorems", toJson 7),
    ("private", toJson ((actual.filter isPrivateName).size)),
    ("stored_bodies_checked", toJson allBodies), ("recursor_rules_checked", toJson allRules),
    ("distinct_axioms", toJson (allowed.map Name.toString))]
  logInfo m!"OUTGOING_INITIAL_TOTAL {total.compress}"
