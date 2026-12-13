module

public import JainFirst.Unconditional.CobordismTransfer.Blocks
import all JainFirst.Unconditional.CobordismTransfer.Blocks
public import JainFirst.Unconditional.CobordismTransfer.Retract
import all JainFirst.Unconditional.CobordismTransfer.Retract
public import JainFirst.Unconditional.CobordismTransfer.Cylinder
import all JainFirst.Unconditional.CobordismTransfer.Cylinder
public import JainFirst.Unconditional.CobordismTransfer.Cross
import all JainFirst.Unconditional.CobordismTransfer.Cross
public import JainFirst.Unconditional.CobordismTransfer.Paper
import all JainFirst.Unconditional.CobordismTransfer.Paper
import Lean

/-! Verify the implication between the two remaining ends of the selected cylinder. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CobordismTransfer.Crossed
#check @JainFirst.Unconditional.CobordismTransfer.read_cross
#check @JainFirst.Unconditional.CobordismTransfer.retract_of_counts
#check @JainFirst.Unconditional.CobordismTransfer.Transfers
#check @JainFirst.Unconditional.CobordismTransfer.transfer
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylinder_retract
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.profile_cross
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.cobordism_transfer

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CobordismTransfer.Blocks,
    `JainFirst.Unconditional.CobordismTransfer.Retract,
    `JainFirst.Unconditional.CobordismTransfer.Cylinder,
    `JainFirst.Unconditional.CobordismTransfer.Cross,
    `JainFirst.Unconditional.CobordismTransfer.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CobordismTransfer.Crossed,
      `JainFirst.Unconditional.CobordismTransfer.Blocks, "definition"),
    (`JainFirst.Unconditional.CobordismTransfer.read_cross,
      `JainFirst.Unconditional.CobordismTransfer.Blocks, "theorem"),
    (`JainFirst.Unconditional.CobordismTransfer.retract_of_counts,
      `JainFirst.Unconditional.CobordismTransfer.Retract, "theorem"),
    (`JainFirst.Unconditional.CobordismTransfer.Transfers,
      `JainFirst.Unconditional.CobordismTransfer.Retract, "definition"),
    (`JainFirst.Unconditional.CobordismTransfer.transfer,
      `JainFirst.Unconditional.CobordismTransfer.Retract, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylinder_retract,
      `JainFirst.Unconditional.CobordismTransfer.Cylinder, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.profile_cross,
      `JainFirst.Unconditional.CobordismTransfer.Cross, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cobordism_transfer,
      `JainFirst.Unconditional.CobordismTransfer.Paper, "theorem")]
  for owner in owners do
    unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) do
      throwError m!"missing a direct public import or full import of {owner}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if owners.contains full.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let required := contracts.map Prod.fst
  for (head, origin, declKind) in contracts do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public contract: {head}"
    let some idx := full.getModuleIdxFor? head
      | throwError m!"missing implementation origin: {head}"
    unless full.header.moduleNames[idx.toNat]! == origin do
      throwError m!"wrong owner of {head}"
    let some info := full.find? head
      | throwError m!"missing contract: {head}"
    match info, declKind with
    | .thmInfo _, "theorem" => pure ()
    | .defnInfo _, "definition" => pure ()
    | .inductInfo _, "inductive" => pure ()
    | _, _ => throwError m!"incorrect declaration kind for {head}"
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
    let some idx := full.getModuleIdxFor? name
      | throwError m!"missing declaration origin: {name}"
    let owner := full.header.moduleNames[idx.toNat]!
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("required", toJson (required.contains name)), ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"COBORDISM_TRANSFER_AXIOMS {row.compress}"
  logInfo m!"COBORDISM_TRANSFER_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
