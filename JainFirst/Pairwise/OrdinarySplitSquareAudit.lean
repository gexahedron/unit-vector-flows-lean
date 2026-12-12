module

public import JainFirst.Pairwise.SplitSquareAlgebra
import all JainFirst.Pairwise.SplitSquareAlgebra
public import JainFirst.Pairwise.SplitSquareVertex
import all JainFirst.Pairwise.SplitSquareVertex
public import JainFirst.Pairwise.OrdinarySplitSquare
import all JainFirst.Pairwise.OrdinarySplitSquare
import Lean

/-! The full graph square, selected vertex count and isolation on the same datum. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 500000
set_option maxHeartbeats 5000000
#check @JainFirst.Pairwise.SplitSquare.factor
#check @JainFirst.Pairwise.SplitSquare.square_of_factors
#check @JainFirst.Pairwise.NativeTorusWeights.selectedHeight_stationary_open
#check @JainFirst.Pairwise.NativeTorusWeights.selectedHeight_scalar_square
#check @JainFirst.Pairwise.GraphCoefficients.nativeBaseCounts_split_square

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.SplitSquareAlgebra,
    `JainFirst.Pairwise.SplitSquareVertex,
    `JainFirst.Pairwise.OrdinarySplitSquare]
  let contracts : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.SplitSquare.factor,
      `JainFirst.Pairwise.SplitSquareAlgebra, false),
    (`JainFirst.Pairwise.SplitSquare.square_of_factors,
      `JainFirst.Pairwise.SplitSquareAlgebra, true),
    (`JainFirst.Pairwise.NativeTorusWeights.selectedHeight_stationary_open,
      `JainFirst.Pairwise.SplitSquareVertex, true),
    (`JainFirst.Pairwise.NativeTorusWeights.selectedHeight_scalar_square,
      `JainFirst.Pairwise.SplitSquareVertex, true),
    (`JainFirst.Pairwise.GraphCoefficients.nativeBaseCounts_split_square,
      `JainFirst.Pairwise.OrdinarySplitSquare, true)]
  for owner in owners do
    unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) do
      throwError m!"missing direct public or import-all view of {owner}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if owners.contains full.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let required := contracts.map Prod.fst
  for (head, origin, isTheorem) in contracts do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public contract: {head}"
    let some idx := full.getModuleIdxFor? head
      | throwError m!"missing implementation origin: {head}"
    unless full.header.moduleNames[idx.toNat]! == origin do
      throwError m!"wrong owner of {head}"
    let some info := full.find? head
      | throwError m!"missing contract: {head}"
    match info, isTheorem with
    | .thmInfo _, true => pure ()
    | .defnInfo _, false => pure ()
    | _, _ => throwError m!"incorrect declaration kind: {head}"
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
    logInfo m!"ORDINARY_SPLIT_SQUARE_AXIOMS {row.compress}"
  logInfo m!"ORDINARY_SPLIT_SQUARE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
