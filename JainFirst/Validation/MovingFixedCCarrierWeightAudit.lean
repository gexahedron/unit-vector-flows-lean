module

public import JainFirst.Unconditional.MovingEndWeights.CarrierLocalConstancy
import all JainFirst.Unconditional.MovingEndWeights.CarrierLocalConstancy
import Lean

/-! Audit local class and field-valued weight on the full original fixed-c
moving native carrier. The original nativePoint readback is part of the
required public theorem type. No sampled ray or analytic phase is audited
as part of this support module. -/

open Lean Elab Command

set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner : Name := `JainFirst.Unconditional.MovingEndWeights.CarrierLocalConstancy
  let head : Name :=
    `JainFirst.Unconditional.MovingEndWeights.fixedC_nativeCarrier_installedClass_and_weight_locallyConstant
  let helper : Name := `JainFirst.Unconditional.MovingEndWeights.carrier_full_paths_and_coefficient_sides
  let helpers : Array Name := #[
    `JainFirst.Unconditional.MovingEndWeights.fixedCWeightDimension,
    `JainFirst.Unconditional.MovingEndWeights.fixedCWeightSphereAnalytic,
    `JainFirst.Unconditional.MovingEndWeights.fixedCWeightSphereSmooth]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless fullEnv.header.moduleNames.contains owner &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError m!"Fixed-c carrier requires its actual direct public and import-all origin: {owner}"
  let names : Array Name := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let closed (e : Expr) : Bool := !e.hasMVar && !e.hasFVar && !e.hasLooseBVars
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  unless names.contains head && publicEnv.contains head && !isPrivateName head do
    throwError m!"Missing public theorem from the actual fixed-c carrier origin: {head}"
  let info := (fullEnv.find? head).get!
  let proof ← match info with
    | .thmInfo thm => pure thm.value
    | _ => throwError m!"Wrong public kernel kind for fixed-c carrier: {head}"
  unless closed info.type && closed proof do
    throwError m!"Open fixed-c carrier theorem type or proof: {head}"
  let typeConstants := info.type.getUsedConstants
  let contractHeads : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.nativeParameter,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.nativePoint,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.installedMovingCoefficientClass,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.relativeStripCoefficientView,
    `JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.installedClassWeight,
    `JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.installedContinuationWeight,
    `IsLocallyConstant]
  unless contractHeads.all (fun n ↦ typeConstants.contains n) &&
      !typeConstants.contains `JainFirst.Pairwise.NativeRelativeContinuationMoving.selectedData do
    throwError "The original fixed-pair-parameter nativePoint class/weight readback was not retained"
  let renderedType ← liftTermElabM do
    withOptions (fun opts =>
      let opts := opts.setBool `pp.deepTerms true
      let opts := opts.set `pp.maxSteps (1000000 : Nat)
      let opts := opts.setBool `pp.proofs true
      let opts := opts.setBool `pp.funBinderTypes true
      opts.setBool `pp.letVarTypes true) do
      return (← Meta.ppExpr info.type).pretty (width := 1000000)
  if renderedType.contains '⋯' then
    throwError m!"Incomplete fixed-c carrier public theorem type: {head}"
  let publicRow := Json.mkObj [
    ("name", toJson head.toString),
    ("module", toJson owner.toString),
    ("kind", toJson "theorem"),
    ("level_parameters", toJson (info.levelParams.map Name.toString)),
    ("type_fingerprint", toJson ((hash info.type).toNat)),
    ("proof_fingerprint", toJson ((hash proof).toNat)),
    ("contract_constants", toJson (contractHeads.map Name.toString)),
    ("type", toJson renderedType)]
  logInfo m!"MOVING_FIXED_C_CARRIER_WEIGHT_PUBLIC {publicRow.compress}"
  let mut seen : Array Name := #[]
  let mut authoredInstances : Array Name := #[]
  let mut authoredPrivate := false
  let mut distinct : Array Name := #[]
  for name in names do
    if seen.contains name then
      throwError m!"Repeated fixed-c carrier declaration: {name}"
    seen := seen.push name
    let owned := (fullEnv.find? name).get!
    let body := owned.value? (allowOpaque := true)
    unless closed owned.type do
      throwError m!"Open fixed-c carrier owned type: {name}"
    if let some value := body then
      unless closed value do
        throwError m!"Open fixed-c carrier owned body: {name}"
    let sourceName := if isPrivateName name then privateToUserName name else name
    if sourceName == helper then
      unless isPrivateName name && !publicEnv.contains name && !authoredPrivate do
        throwError m!"Wrong visibility or duplicate private fixed-c carrier helper: {name}"
      match owned with
      | .thmInfo _ => authoredPrivate := true
      | _ => throwError m!"Wrong kernel kind for private fixed-c carrier helper: {name}"
    if helpers.contains sourceName then
      if authoredInstances.contains sourceName then
        throwError m!"Duplicated fixed-c carrier authored local instance: {sourceName}"
      authoredInstances := authoredInstances.push sourceName
    let axioms ← collectAxioms name
    if name == head then
      unless axioms.size == allowed.size && allowed.all (fun a ↦ axioms.contains a) do
        throwError m!"Exact Std3 guard mismatch for fixed-c carrier theorem: {name}"
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive fixed-c carrier axiom in {name}: {axiomName}"
      unless distinct.contains axiomName do
        distinct := distinct.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf owned)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson (name == head)),
      ("authored_local_instance", toJson (helpers.contains sourceName)),
      ("authored_private_theorem", toJson (sourceName == helper)),
      ("type_fingerprint", toJson ((hash owned.type).toNat)),
      ("body_fingerprint", toJson (body.map (fun e ↦ (hash e).toNat))),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"MOVING_FIXED_C_CARRIER_WEIGHT_AXIOMS {row.compress}"
  unless authoredPrivate && authoredInstances.size == helpers.size &&
      helpers.all (fun h ↦ authoredInstances.contains h) do
    throwError "Missing authored fixed-c carrier local instance or private theorem"
  unless distinct.size == allowed.size && allowed.all (fun a ↦ distinct.contains a) do
    throwError "The exhaustive fixed-c carrier axiom union is not Std3"
  let summary := Json.mkObj [
    ("modules", toJson (1 : Nat)),
    ("module", toJson owner.toString),
    ("declarations", toJson seen.size),
    ("private", toJson ((seen.filter isPrivateName).size)),
    ("exported", toJson ((seen.filter publicEnv.contains).size)),
    ("required_public", toJson (1 : Nat)),
    ("required_theorems", toJson (1 : Nat)),
    ("literal_guard_heads", toJson (1 : Nat)),
    ("expanded_public_types", toJson (1 : Nat)),
    ("authored_local_instances", toJson authoredInstances.size),
    ("authored_private_theorems", toJson (1 : Nat)),
    ("public_head_order", toJson ([head].map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((distinct.qsort Name.quickLt).map Name.toString))]
  logInfo m!"MOVING_FIXED_C_CARRIER_WEIGHT_TOTAL {summary.compress}"

/-- info: 'JainFirst.Unconditional.MovingEndWeights.fixedC_nativeCarrier_installedClass_and_weight_locallyConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.MovingEndWeights.fixedC_nativeCarrier_installedClass_and_weight_locallyConstant
