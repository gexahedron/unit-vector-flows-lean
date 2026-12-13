module

public import JainFirst.Unconditional.CompactRelativeEnergy.Energy
import all JainFirst.Unconditional.CompactRelativeEnergy.Energy
public import JainFirst.Unconditional.CompactRelativeEnergy.Paper
import all JainFirst.Unconditional.CompactRelativeEnergy.Paper
public import JainFirst.Unconditional.CompactRelativeEnergy.Difference
import all JainFirst.Unconditional.CompactRelativeEnergy.Difference
import Lean

/-! Audit fixed-index energy over the three actual compact relative families. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactRelativeEnergy.Measured
#check @JainFirst.Unconditional.CompactRelativeEnergy.measured_index
#check @JainFirst.Unconditional.CompactRelativeEnergy.measured_level
#check @JainFirst.Unconditional.CompactRelativeEnergy.equal_index_area
#check @JainFirst.Unconditional.CompactRelativeEnergy.EnergyBound
#check @JainFirst.Unconditional.CompactRelativeEnergy.all_necks_energy
#check @JainFirst.Unconditional.CompactRelativeEnergy.paper_compact_relative_energy
#check @JainFirst.Unconditional.CompactRelativeEnergy.varying_difference

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactRelativeEnergy.Energy,
    `JainFirst.Unconditional.CompactRelativeEnergy.Paper,
    `JainFirst.Unconditional.CompactRelativeEnergy.Difference]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactRelativeEnergy.Measured,
      `JainFirst.Unconditional.CompactRelativeEnergy.Energy, "definition"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.measured_index,
      `JainFirst.Unconditional.CompactRelativeEnergy.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.measured_level,
      `JainFirst.Unconditional.CompactRelativeEnergy.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.equal_index_area,
      `JainFirst.Unconditional.CompactRelativeEnergy.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.EnergyBound,
      `JainFirst.Unconditional.CompactRelativeEnergy.Energy, "definition"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.all_necks_energy,
      `JainFirst.Unconditional.CompactRelativeEnergy.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.paper_compact_relative_energy,
      `JainFirst.Unconditional.CompactRelativeEnergy.Paper, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeEnergy.varying_difference,
      `JainFirst.Unconditional.CompactRelativeEnergy.Difference, "theorem")]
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
    logInfo m!"COMPACT_RELATIVE_ENERGY_AXIOMS {row.compress}"
  logInfo m!"COMPACT_RELATIVE_ENERGY_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
