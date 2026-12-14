module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Basis
import all JainFirst.Unconditional.SelectedEdgeReplacement.Basis
public import JainFirst.Unconditional.SelectedEdgeReplacement.Row
import all JainFirst.Unconditional.SelectedEdgeReplacement.Row
public import JainFirst.Unconditional.SelectedEdgeReplacement.Incoming
import all JainFirst.Unconditional.SelectedEdgeReplacement.Incoming
public import JainFirst.Unconditional.SelectedEdgeReplacement.Outgoing
import all JainFirst.Unconditional.SelectedEdgeReplacement.Outgoing
public import JainFirst.Unconditional.SelectedEdgeReplacement.Read
import all JainFirst.Unconditional.SelectedEdgeReplacement.Read
public import JainFirst.Unconditional.SelectedEdgeReplacement.Index
import all JainFirst.Unconditional.SelectedEdgeReplacement.Index
public import JainFirst.Unconditional.SelectedEdgeReplacement.Transfer
import all JainFirst.Unconditional.SelectedEdgeReplacement.Transfer
public import JainFirst.Unconditional.SelectedEdgeReplacement.Labels
import all JainFirst.Unconditional.SelectedEdgeReplacement.Labels
public import JainFirst.Unconditional.SelectedEdgeReplacement.Drops
import all JainFirst.Unconditional.SelectedEdgeReplacement.Drops
public import JainFirst.Unconditional.SelectedEdgeReplacement.Apply
import all JainFirst.Unconditional.SelectedEdgeReplacement.Apply
public import JainFirst.Unconditional.SelectedEdgeReplacement.Paper
import all JainFirst.Unconditional.SelectedEdgeReplacement.Paper
import Lean

/-! Audit edge replacement on the selected ordinary operators. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.SelectedEdgeReplacement.ExactCount
#check @JainFirst.Unconditional.SelectedEdgeReplacement.read_count
#check @JainFirst.Unconditional.SelectedEdgeReplacement.change_basis
#check @JainFirst.Unconditional.SelectedEdgeReplacement.Drop
#check @JainFirst.Unconditional.SelectedEdgeReplacement.row_drop
#check @JainFirst.Unconditional.SelectedEdgeReplacement.StageExact
#check @JainFirst.Unconditional.SelectedEdgeReplacement.EndExact
#check @JainFirst.Unconditional.SelectedEdgeReplacement.incoming_iff
#check @JainFirst.Unconditional.SelectedEdgeReplacement.isolated_transport
#check @JainFirst.Unconditional.SelectedEdgeReplacement.outgoing_iff
#check @JainFirst.Unconditional.SelectedEdgeReplacement.end_iff
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.outgoing_end_exact
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.incoming_end_exact
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.transfer_on_ends
#check @JainFirst.Unconditional.SelectedEdgeReplacement.labelled_iff
#check @JainFirst.Unconditional.SelectedEdgeReplacement.labelled_drop
#check @JainFirst.Unconditional.SelectedEdgeReplacement.compact_drops
#check @JainFirst.Unconditional.SelectedEdgeReplacement.apply_drops
#check @JainFirst.Unconditional.SelectedEdgeReplacement.edge_replacement

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.SelectedEdgeReplacement.Basis,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Row,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Incoming,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Outgoing,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Read,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Index,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Transfer,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Labels,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Drops,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Apply,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.SelectedEdgeReplacement.ExactCount,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Basis, "definition"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.read_count,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Basis, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.change_basis,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Basis, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.Drop,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Row, "definition"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.row_drop,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Row, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.StageExact,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Incoming, "definition"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.EndExact,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Incoming, "definition"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.incoming_iff,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Incoming, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.isolated_transport,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Outgoing, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.outgoing_iff,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Outgoing, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.end_iff,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Read, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.outgoing_end_exact,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Index, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.incoming_end_exact,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Index, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.transfer_on_ends,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Transfer, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.labelled_iff,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Labels, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.labelled_drop,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Labels, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.compact_drops,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Drops, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.apply_drops,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Apply, "theorem"),
    (`JainFirst.Unconditional.SelectedEdgeReplacement.edge_replacement,
      `JainFirst.Unconditional.SelectedEdgeReplacement.Paper, "theorem")]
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
    logInfo m!"SELECTED_EDGE_REPLACEMENT_AXIOMS {row.compress}"
  logInfo m!"SELECTED_EDGE_REPLACEMENT_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
