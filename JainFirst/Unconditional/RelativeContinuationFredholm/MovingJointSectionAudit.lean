module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingJointSection
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingJointSection
import Lean

/-! Inspect the moving tracks, the original parameter derivative and the
branch-specific section witnesses at the same native centre. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 500000
set_option maxHeartbeats 4500000

#check @JainFirst.Unconditional.RelativeContinuationFredholm.movingJointSection_boundary
#check @JainFirst.Unconditional.RelativeContinuationFredholm.movingJointSection_parameter
#check @JainFirst.Unconditional.RelativeContinuationFredholm.exists_movingJointSection

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owner := `JainFirst.Unconditional.RelativeContinuationFredholm.MovingJointSection
  let required : Array Name := #[`JainFirst.Unconditional.RelativeContinuationFredholm.movingJointSection_boundary, `JainFirst.Unconditional.RelativeContinuationFredholm.movingJointSection_parameter, `JainFirst.Unconditional.RelativeContinuationFredholm.exists_movingJointSection]
  unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
      env.imports.any (fun i ↦ i.module == owner && i.isExported) do
    throwError "need direct public and import-all views of the implementation"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if full.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  for head in required do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public theorem from the expected origin: {head}"
    let some (.thmInfo info) := full.find? head
      | throwError m!"expected a theorem: {head}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"open theorem type: {head}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some info := full.find? name
      | throwError m!"missing declaration: {name}"
    if let .axiomInfo _ := info then throwError m!"new axiom: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"unexpected axiom in {name}: {ax}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("required", toJson (required.contains name)), ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"MOVING_JOINT_SECTION_AXIOMS {row.compress}"
  logInfo m!"MOVING_JOINT_SECTION_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
