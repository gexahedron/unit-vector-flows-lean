module

public import JainFirst.Unconditional.CompactEndResidual.Window
import all JainFirst.Unconditional.CompactEndResidual.Window
public import JainFirst.Unconditional.CompactEndResidual.Decay
import all JainFirst.Unconditional.CompactEndResidual.Decay
public import JainFirst.Unconditional.CompactEndResidual.Outer
import all JainFirst.Unconditional.CompactEndResidual.Outer
public import JainFirst.Unconditional.CompactEndResidual.Breaking
import all JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.CompactEndResidual.Paper
import all JainFirst.Unconditional.CompactEndResidual.Paper
import Lean

/-! Check every signature and recursively audit the physical end residual on the selected compact data. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactEndResidual.physicalNorm
#check @JainFirst.Unconditional.CompactEndResidual.window_bound
#check @JainFirst.Unconditional.CompactEndResidual.negative_decay
#check @JainFirst.Unconditional.CompactEndResidual.positive_decay
#check @JainFirst.Unconditional.CompactEndResidual.Relative
#check @JainFirst.Unconditional.CompactEndResidual.tails
#check @JainFirst.Unconditional.CompactEndResidual.jets
#check @JainFirst.Unconditional.CompactEndResidual.Breaking
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.length
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.preglue
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.error
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.decay
#check @JainFirst.Unconditional.CompactEndResidual.paper_compact_end_residual

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactEndResidual.Window,
    `JainFirst.Unconditional.CompactEndResidual.Decay,
    `JainFirst.Unconditional.CompactEndResidual.Outer,
    `JainFirst.Unconditional.CompactEndResidual.Breaking,
    `JainFirst.Unconditional.CompactEndResidual.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactEndResidual.physicalNorm,
      `JainFirst.Unconditional.CompactEndResidual.Window, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.window_bound,
      `JainFirst.Unconditional.CompactEndResidual.Window, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.negative_decay,
      `JainFirst.Unconditional.CompactEndResidual.Decay, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.positive_decay,
      `JainFirst.Unconditional.CompactEndResidual.Decay, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.Relative,
      `JainFirst.Unconditional.CompactEndResidual.Outer, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.tails,
      `JainFirst.Unconditional.CompactEndResidual.Outer, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.jets,
      `JainFirst.Unconditional.CompactEndResidual.Outer, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking,
      `JainFirst.Unconditional.CompactEndResidual.Breaking, "inductive"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.length,
      `JainFirst.Unconditional.CompactEndResidual.Breaking, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.preglue,
      `JainFirst.Unconditional.CompactEndResidual.Breaking, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.error,
      `JainFirst.Unconditional.CompactEndResidual.Breaking, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.decay,
      `JainFirst.Unconditional.CompactEndResidual.Breaking, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.paper_compact_end_residual,
      `JainFirst.Unconditional.CompactEndResidual.Paper, "theorem")]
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
    logInfo m!"COMPACT_END_RESIDUAL_AXIOMS {row.compress}"
  logInfo m!"COMPACT_END_RESIDUAL_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
