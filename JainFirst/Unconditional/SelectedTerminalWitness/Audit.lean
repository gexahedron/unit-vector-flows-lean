module

public import JainFirst.Unconditional.SelectedTerminalWitness.Moving
import all JainFirst.Unconditional.SelectedTerminalWitness.Moving
public import JainFirst.Unconditional.SelectedTerminalWitness.Step
import all JainFirst.Unconditional.SelectedTerminalWitness.Step
public import JainFirst.Unconditional.SelectedTerminalWitness.Paper
import all JainFirst.Unconditional.SelectedTerminalWitness.Paper
import Lean

/-! Audit propagation to a genuine kernel vector on the original final operator. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.SelectedTerminalWitness.moving_choices
#check @JainFirst.Unconditional.SelectedTerminalWitness.DropAt
#check @JainFirst.Unconditional.SelectedTerminalWitness.drop_at
#check @JainFirst.Unconditional.SelectedTerminalWitness.exclude_exact
#check @JainFirst.Unconditional.SelectedTerminalWitness.terminal_witness

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.SelectedTerminalWitness.Moving,
    `JainFirst.Unconditional.SelectedTerminalWitness.Step,
    `JainFirst.Unconditional.SelectedTerminalWitness.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.SelectedTerminalWitness.moving_choices,
      `JainFirst.Unconditional.SelectedTerminalWitness.Moving, "theorem"),
    (`JainFirst.Unconditional.SelectedTerminalWitness.DropAt,
      `JainFirst.Unconditional.SelectedTerminalWitness.Step, "definition"),
    (`JainFirst.Unconditional.SelectedTerminalWitness.drop_at,
      `JainFirst.Unconditional.SelectedTerminalWitness.Step, "theorem"),
    (`JainFirst.Unconditional.SelectedTerminalWitness.exclude_exact,
      `JainFirst.Unconditional.SelectedTerminalWitness.Paper, "theorem"),
    (`JainFirst.Unconditional.SelectedTerminalWitness.terminal_witness,
      `JainFirst.Unconditional.SelectedTerminalWitness.Paper, "theorem")]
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
    logInfo m!"SELECTED_TERMINAL_WITNESS_AXIOMS {row.compress}"
  logInfo m!"SELECTED_TERMINAL_WITNESS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
