module

public import JainFirst.Unconditional.SelectedTorusError.Word
import all JainFirst.Unconditional.SelectedTorusError.Word
public import JainFirst.Unconditional.SelectedTorusError.Level
import all JainFirst.Unconditional.SelectedTorusError.Level
public import JainFirst.Unconditional.SelectedTorusError.Closed
import all JainFirst.Unconditional.SelectedTorusError.Closed
public import JainFirst.Unconditional.SelectedTorusError.Count
import all JainFirst.Unconditional.SelectedTorusError.Count
public import JainFirst.Unconditional.SelectedTorusError.Crossing
import all JainFirst.Unconditional.SelectedTorusError.Crossing
public import JainFirst.Unconditional.SelectedTorusError.Gauge
import all JainFirst.Unconditional.SelectedTorusError.Gauge
public import JainFirst.Unconditional.SelectedTorusError.Paper
import all JainFirst.Unconditional.SelectedTorusError.Paper
import Lean

/-! Audit cycle exclusion on the selected first torus. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.SelectedTorusError.Word
#check @JainFirst.Unconditional.SelectedTorusError.one
#check @JainFirst.Unconditional.SelectedTorusError.snoc
#check @JainFirst.Unconditional.SelectedTorusError.enumerate
#check @JainFirst.Unconditional.SelectedTorusError.signed_area
#check @JainFirst.Unconditional.SelectedTorusError.level_class
#check @JainFirst.Unconditional.SelectedTorusError.stationary_record
#check @JainFirst.Unconditional.SelectedTorusError.closed_word
#check @JainFirst.Unconditional.SelectedTorusError.SmallCurvature
#check @JainFirst.Unconditional.SelectedTorusError.Crossing
#check @JainFirst.Unconditional.SelectedTorusError.CycleFree
#check @JainFirst.Unconditional.SelectedTorusError.cycle_free
#check @JainFirst.Unconditional.SelectedTorusError.split_energy
#check @JainFirst.Unconditional.SelectedTorusError.gauge_entry
#check @JainFirst.Unconditional.SelectedTorusError.normalized_energy
#check @JainFirst.Unconditional.SelectedTorusError.torus_crossing
#check @JainFirst.Unconditional.SelectedTorusError.torus_cycle_free

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.SelectedTorusError.Word,
    `JainFirst.Unconditional.SelectedTorusError.Level,
    `JainFirst.Unconditional.SelectedTorusError.Closed,
    `JainFirst.Unconditional.SelectedTorusError.Count,
    `JainFirst.Unconditional.SelectedTorusError.Crossing,
    `JainFirst.Unconditional.SelectedTorusError.Gauge,
    `JainFirst.Unconditional.SelectedTorusError.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.SelectedTorusError.Word,
      `JainFirst.Unconditional.SelectedTorusError.Word, "definition"),
    (`JainFirst.Unconditional.SelectedTorusError.one,
      `JainFirst.Unconditional.SelectedTorusError.Word, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.snoc,
      `JainFirst.Unconditional.SelectedTorusError.Word, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.enumerate,
      `JainFirst.Unconditional.SelectedTorusError.Word, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.signed_area,
      `JainFirst.Unconditional.SelectedTorusError.Level, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.level_class,
      `JainFirst.Unconditional.SelectedTorusError.Level, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.stationary_record,
      `JainFirst.Unconditional.SelectedTorusError.Closed, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.closed_word,
      `JainFirst.Unconditional.SelectedTorusError.Closed, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.SmallCurvature,
      `JainFirst.Unconditional.SelectedTorusError.Count, "definition"),
    (`JainFirst.Unconditional.SelectedTorusError.Crossing,
      `JainFirst.Unconditional.SelectedTorusError.Count, "definition"),
    (`JainFirst.Unconditional.SelectedTorusError.CycleFree,
      `JainFirst.Unconditional.SelectedTorusError.Count, "definition"),
    (`JainFirst.Unconditional.SelectedTorusError.cycle_free,
      `JainFirst.Unconditional.SelectedTorusError.Count, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.split_energy,
      `JainFirst.Unconditional.SelectedTorusError.Crossing, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.gauge_entry,
      `JainFirst.Unconditional.SelectedTorusError.Gauge, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.normalized_energy,
      `JainFirst.Unconditional.SelectedTorusError.Gauge, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.torus_crossing,
      `JainFirst.Unconditional.SelectedTorusError.Paper, "theorem"),
    (`JainFirst.Unconditional.SelectedTorusError.torus_cycle_free,
      `JainFirst.Unconditional.SelectedTorusError.Paper, "theorem")]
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
    logInfo m!"SELECTED_TORUS_ERROR_AXIOMS {row.compress}"
  logInfo m!"SELECTED_TORUS_ERROR_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
