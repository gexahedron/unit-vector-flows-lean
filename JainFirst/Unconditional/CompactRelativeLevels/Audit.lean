module

public import JainFirst.Unconditional.CompactRelativeLevels.Chart
import all JainFirst.Unconditional.CompactRelativeLevels.Chart
public import JainFirst.Unconditional.CompactRelativeLevels.Joint
import all JainFirst.Unconditional.CompactRelativeLevels.Joint
public import JainFirst.Unconditional.CompactRelativeLevels.Mass
import all JainFirst.Unconditional.CompactRelativeLevels.Mass
public import JainFirst.Unconditional.CompactRelativeLevels.Energy
import all JainFirst.Unconditional.CompactRelativeLevels.Energy
public import JainFirst.Unconditional.CompactRelativeLevels.Gap
import all JainFirst.Unconditional.CompactRelativeLevels.Gap
public import JainFirst.Unconditional.CompactRelativeLevels.Tail
import all JainFirst.Unconditional.CompactRelativeLevels.Tail
public import JainFirst.Unconditional.CompactRelativeLevels.Read
import all JainFirst.Unconditional.CompactRelativeLevels.Read
public import JainFirst.Unconditional.CompactRelativeLevels.Ordered
import all JainFirst.Unconditional.CompactRelativeLevels.Ordered
public import JainFirst.Unconditional.CompactRelativeLevels.Uniform
import all JainFirst.Unconditional.CompactRelativeLevels.Uniform
public import JainFirst.Unconditional.CompactRelativeLevels.Costs
import all JainFirst.Unconditional.CompactRelativeLevels.Costs
public import JainFirst.Unconditional.CompactRelativeLevels.Paper
import all JainFirst.Unconditional.CompactRelativeLevels.Paper
import Lean

/-! Audit every implementation declaration of the ordered compact homotopy level extraction. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactRelativeLevels.familyJet
#check @JainFirst.Unconditional.CompactRelativeLevels.familyJet_agrees
#check @JainFirst.Unconditional.CompactRelativeLevels.familyJet_continuous
#check @JainFirst.Unconditional.CompactRelativeLevels.family_density_joint
#check @JainFirst.Unconditional.CompactRelativeLevels.varying_mass
#check @JainFirst.Unconditional.CompactRelativeLevels.varying_energy
#check @JainFirst.Unconditional.CompactRelativeLevels.varying_pay
#check @JainFirst.Unconditional.CompactRelativeLevels.EndCost
#check @JainFirst.Unconditional.CompactRelativeLevels.limit_cost
#check @JainFirst.Unconditional.CompactRelativeLevels.autonomous_region
#check @JainFirst.Unconditional.CompactRelativeLevels.keep_region
#check @JainFirst.Unconditional.CompactRelativeLevels.keep_canonical
#check @JainFirst.Unconditional.CompactRelativeLevels.subprofile
#check @JainFirst.Unconditional.CompactRelativeLevels.AtCentre
#check @JainFirst.Unconditional.CompactRelativeLevels.keep_centre
#check @JainFirst.Unconditional.CompactRelativeLevels.Additional
#check @JainFirst.Unconditional.CompactRelativeLevels.CompactLevels
#check @JainFirst.Unconditional.CompactRelativeLevels.compact_levels
#check @JainFirst.Unconditional.CompactRelativeLevels.AllLevels
#check @JainFirst.Unconditional.CompactRelativeLevels.all_levels
#check @JainFirst.Unconditional.CompactRelativeLevels.cost_image
#check @JainFirst.Unconditional.CompactRelativeLevels.cost_ordinary
#check @JainFirst.Unconditional.CompactRelativeLevels.cost_auxiliary
#check @JainFirst.Unconditional.CompactRelativeLevels.paper_compact_relative_levels

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactRelativeLevels.Chart,
    `JainFirst.Unconditional.CompactRelativeLevels.Joint,
    `JainFirst.Unconditional.CompactRelativeLevels.Mass,
    `JainFirst.Unconditional.CompactRelativeLevels.Energy,
    `JainFirst.Unconditional.CompactRelativeLevels.Gap,
    `JainFirst.Unconditional.CompactRelativeLevels.Tail,
    `JainFirst.Unconditional.CompactRelativeLevels.Read,
    `JainFirst.Unconditional.CompactRelativeLevels.Ordered,
    `JainFirst.Unconditional.CompactRelativeLevels.Uniform,
    `JainFirst.Unconditional.CompactRelativeLevels.Costs,
    `JainFirst.Unconditional.CompactRelativeLevels.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactRelativeLevels.familyJet,
      `JainFirst.Unconditional.CompactRelativeLevels.Chart, "definition"),
    (`JainFirst.Unconditional.CompactRelativeLevels.familyJet_agrees,
      `JainFirst.Unconditional.CompactRelativeLevels.Chart, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.familyJet_continuous,
      `JainFirst.Unconditional.CompactRelativeLevels.Chart, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.family_density_joint,
      `JainFirst.Unconditional.CompactRelativeLevels.Joint, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.varying_mass,
      `JainFirst.Unconditional.CompactRelativeLevels.Mass, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.varying_energy,
      `JainFirst.Unconditional.CompactRelativeLevels.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.varying_pay,
      `JainFirst.Unconditional.CompactRelativeLevels.Gap, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.EndCost,
      `JainFirst.Unconditional.CompactRelativeLevels.Tail, "definition"),
    (`JainFirst.Unconditional.CompactRelativeLevels.limit_cost,
      `JainFirst.Unconditional.CompactRelativeLevels.Tail, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.autonomous_region,
      `JainFirst.Unconditional.CompactRelativeLevels.Read, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.keep_region,
      `JainFirst.Unconditional.CompactRelativeLevels.Read, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.keep_canonical,
      `JainFirst.Unconditional.CompactRelativeLevels.Read, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.subprofile,
      `JainFirst.Unconditional.CompactRelativeLevels.Read, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.AtCentre,
      `JainFirst.Unconditional.CompactRelativeLevels.Ordered, "definition"),
    (`JainFirst.Unconditional.CompactRelativeLevels.keep_centre,
      `JainFirst.Unconditional.CompactRelativeLevels.Ordered, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.Additional,
      `JainFirst.Unconditional.CompactRelativeLevels.Ordered, "definition"),
    (`JainFirst.Unconditional.CompactRelativeLevels.CompactLevels,
      `JainFirst.Unconditional.CompactRelativeLevels.Ordered, "definition"),
    (`JainFirst.Unconditional.CompactRelativeLevels.compact_levels,
      `JainFirst.Unconditional.CompactRelativeLevels.Ordered, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.AllLevels,
      `JainFirst.Unconditional.CompactRelativeLevels.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactRelativeLevels.all_levels,
      `JainFirst.Unconditional.CompactRelativeLevels.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.cost_image,
      `JainFirst.Unconditional.CompactRelativeLevels.Costs, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.cost_ordinary,
      `JainFirst.Unconditional.CompactRelativeLevels.Costs, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.cost_auxiliary,
      `JainFirst.Unconditional.CompactRelativeLevels.Costs, "theorem"),
    (`JainFirst.Unconditional.CompactRelativeLevels.paper_compact_relative_levels,
      `JainFirst.Unconditional.CompactRelativeLevels.Paper, "theorem")]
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
    logInfo m!"COMPACT_RELATIVE_LEVELS_AXIOMS {row.compress}"
  logInfo m!"COMPACT_RELATIVE_LEVELS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
