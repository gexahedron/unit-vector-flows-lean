module

public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Energy
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Energy
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Family
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Family
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Reading
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Reading
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Models
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Models
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Windows
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Windows
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Long
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Long
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Graph
import all JainFirst.Unconditional.CompactHomotopySmallEnergy.Graph
import Lean

/-! Audit the native gradients for every neck of the three compact comparisons. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_physical_pairing_bound
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_physical_density_bound
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_uniform_physical_gradient
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_uniform_fixed_reading_gradient
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.selectedCompactRelativeData_fixedDirection_jointSmooth
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.neckFamily
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.neckFamily_data
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.middleFamily
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.middleFamily_agrees
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.Reads
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.reads_constant
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.short_reading
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.long_reading
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform.and
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.EstimateAt
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.AllNecks
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.ForReadings
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.uniform_for_readings
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.uniform_compact_gradient
#check @JainFirst.Unconditional.CompactHomotopySmallEnergy.selected_compact_small_energy

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Energy,
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Family,
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Reading,
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Models,
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Windows,
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Long,
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform,
    `JainFirst.Unconditional.CompactHomotopySmallEnergy.Graph]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_physical_pairing_bound,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_physical_density_bound,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_uniform_physical_gradient,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Family, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.exists_uniform_fixed_reading_gradient,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Reading, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.selectedCompactRelativeData_fixedDirection_jointSmooth,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Models, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.neckFamily,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Models, "definition"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.neckFamily_data,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Models, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.middleFamily,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Models, "definition"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.middleFamily_agrees,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Models, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.Reads,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Windows, "definition"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.reads_constant,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Windows, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.short_reading,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Windows, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.long_reading,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Long, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform.and,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.EstimateAt,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.AllNecks,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.ForReadings,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.uniform_for_readings,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.uniform_compact_gradient,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopySmallEnergy.selected_compact_small_energy,
      `JainFirst.Unconditional.CompactHomotopySmallEnergy.Graph, "theorem")]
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
    logInfo m!"COMPACT_SMALL_ENERGY_AXIOMS {row.compress}"
  logInfo m!"COMPACT_SMALL_ENERGY_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
