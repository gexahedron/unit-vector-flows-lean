module

public import JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal
import all JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal
import Lean

/-! Audit the diagonal on the two selected crossing fibres. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.SelectedVertexDiagonal.swap_orbits
#check @JainFirst.Unconditional.SelectedVertexDiagonal.crossing_product
#check @JainFirst.Unconditional.SelectedVertexDiagonal.Vanishes
#check @JainFirst.Unconditional.SelectedVertexDiagonal.diagonal_zero

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.SelectedVertexDiagonal.swap_orbits,
      `JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal, "theorem"),
    (`JainFirst.Unconditional.SelectedVertexDiagonal.crossing_product,
      `JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal, "theorem"),
    (`JainFirst.Unconditional.SelectedVertexDiagonal.Vanishes,
      `JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal, "definition"),
    (`JainFirst.Unconditional.SelectedVertexDiagonal.diagonal_zero,
      `JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal, "theorem")]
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
    logInfo m!"SELECTED_VERTEX_DIAGONAL_AXIOMS {row.compress}"
  logInfo m!"SELECTED_VERTEX_DIAGONAL_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
