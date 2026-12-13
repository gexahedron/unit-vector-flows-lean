module

public import JainFirst.Unconditional.CompactEndCoverage.Fields
import all JainFirst.Unconditional.CompactEndCoverage.Fields
public import JainFirst.Unconditional.CompactEndCoverage.Physical
import all JainFirst.Unconditional.CompactEndCoverage.Physical
public import JainFirst.Unconditional.CompactEndCoverage.Core
import all JainFirst.Unconditional.CompactEndCoverage.Core
public import JainFirst.Unconditional.CompactEndCoverage.Extend
import all JainFirst.Unconditional.CompactEndCoverage.Extend
public import JainFirst.Unconditional.CompactEndCoverage.Bounds
import all JainFirst.Unconditional.CompactEndCoverage.Bounds
public import JainFirst.Unconditional.CompactEndCoverage.Solve
import all JainFirst.Unconditional.CompactEndCoverage.Solve
public import JainFirst.Unconditional.CompactEndCoverage.Offset
import all JainFirst.Unconditional.CompactEndCoverage.Offset
public import JainFirst.Unconditional.CompactEndCoverage.Tail
import all JainFirst.Unconditional.CompactEndCoverage.Tail
public import JainFirst.Unconditional.CompactEndCoverage.Coordinates
import all JainFirst.Unconditional.CompactEndCoverage.Coordinates
public import JainFirst.Unconditional.CompactEndCoverage.Normalize
import all JainFirst.Unconditional.CompactEndCoverage.Normalize
public import JainFirst.Unconditional.CompactEndCoverage.Density
import all JainFirst.Unconditional.CompactEndCoverage.Density
public import JainFirst.Unconditional.CompactEndCoverage.Jets
import all JainFirst.Unconditional.CompactEndCoverage.Jets
public import JainFirst.Unconditional.CompactEndCoverage.Capture
import all JainFirst.Unconditional.CompactEndCoverage.Capture
public import JainFirst.Unconditional.CompactEndCoverage.Away
import all JainFirst.Unconditional.CompactEndCoverage.Away
public import JainFirst.Unconditional.CompactEndCoverage.Mass
import all JainFirst.Unconditional.CompactEndCoverage.Mass
public import JainFirst.Unconditional.CompactEndCoverage.Whole
import all JainFirst.Unconditional.CompactEndCoverage.Whole
public import JainFirst.Unconditional.CompactEndCoverage.Coverage
import all JainFirst.Unconditional.CompactEndCoverage.Coverage
public import JainFirst.Unconditional.CompactEndCoverage.Paper
import all JainFirst.Unconditional.CompactEndCoverage.Paper
import Lean

/-! Audit both compact end-breaking collars on the three selected paper bases. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactEndCoverage.Fields
#check @JainFirst.Unconditional.CompactEndCoverage.clock
#check @JainFirst.Unconditional.CompactEndCoverage.read_clock
#check @JainFirst.Unconditional.CompactEndCoverage.common_domain
#check @JainFirst.Unconditional.CompactEndCoverage.exists_fields
#check @JainFirst.Unconditional.CompactEndCoverage.physical
#check @JainFirst.Unconditional.CompactEndCoverage.physical_window
#check @JainFirst.Unconditional.CompactEndCoverage.window_chain
#check @JainFirst.Unconditional.CompactEndCoverage.zero_chain
#check @JainFirst.Unconditional.CompactEndCoverage.atPoint
#check @JainFirst.Unconditional.CompactEndCoverage.symbolAt
#check @JainFirst.Unconditional.CompactEndCoverage.factor_core
#check @JainFirst.Unconditional.CompactEndCoverage.factor_extend
#check @JainFirst.Unconditional.CompactEndCoverage.joint_control
#check @JainFirst.Unconditional.CompactEndCoverage.Corrected
#check @JainFirst.Unconditional.CompactEndCoverage.solve_joint
#check @JainFirst.Unconditional.CompactEndCoverage.offset_decay
#check @JainFirst.Unconditional.CompactEndCoverage.Tail
#check @JainFirst.Unconditional.CompactEndCoverage.exists_tail
#check @JainFirst.Unconditional.CompactEndCoverage.Tail.length
#check @JainFirst.Unconditional.CompactEndCoverage.Tail.read
#check @JainFirst.Unconditional.CompactEndCoverage.readout_actual
#check @JainFirst.Unconditional.CompactEndCoverage.coordinates
#check @JainFirst.Unconditional.CompactEndCoverage.escape
#check @JainFirst.Unconditional.CompactEndCoverage.normalize
#check @JainFirst.Unconditional.CompactEndCoverage.density_of_limit
#check @JainFirst.Unconditional.CompactEndCoverage.difference_jet
#check @JainFirst.Unconditional.CompactEndCoverage.recovered_zero
#check @JainFirst.Unconditional.CompactEndCoverage.capture_nearby
#check @JainFirst.Unconditional.CompactEndCoverage.away_from_pair
#check @JainFirst.Unconditional.CompactEndCoverage.compact_near_ends
#check @JainFirst.Unconditional.CompactEndCoverage.centreMap
#check @JainFirst.Unconditional.CompactEndCoverage.centreEnergy
#check @JainFirst.Unconditional.CompactEndCoverage.whole
#check @JainFirst.Unconditional.CompactEndCoverage.Tail.Covers
#check @JainFirst.Unconditional.CompactEndCoverage.Tail.covers
#check @JainFirst.Unconditional.CompactEndCoverage.end_coverage
#check @JainFirst.Unconditional.CompactEndCoverage.paper_compact_end_coverage

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactEndCoverage.Fields,
    `JainFirst.Unconditional.CompactEndCoverage.Physical,
    `JainFirst.Unconditional.CompactEndCoverage.Core,
    `JainFirst.Unconditional.CompactEndCoverage.Extend,
    `JainFirst.Unconditional.CompactEndCoverage.Bounds,
    `JainFirst.Unconditional.CompactEndCoverage.Solve,
    `JainFirst.Unconditional.CompactEndCoverage.Offset,
    `JainFirst.Unconditional.CompactEndCoverage.Tail,
    `JainFirst.Unconditional.CompactEndCoverage.Coordinates,
    `JainFirst.Unconditional.CompactEndCoverage.Normalize,
    `JainFirst.Unconditional.CompactEndCoverage.Density,
    `JainFirst.Unconditional.CompactEndCoverage.Jets,
    `JainFirst.Unconditional.CompactEndCoverage.Capture,
    `JainFirst.Unconditional.CompactEndCoverage.Away,
    `JainFirst.Unconditional.CompactEndCoverage.Mass,
    `JainFirst.Unconditional.CompactEndCoverage.Whole,
    `JainFirst.Unconditional.CompactEndCoverage.Coverage,
    `JainFirst.Unconditional.CompactEndCoverage.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactEndCoverage.Fields,
      `JainFirst.Unconditional.CompactEndCoverage.Fields, "inductive"),
    (`JainFirst.Unconditional.CompactEndCoverage.clock,
      `JainFirst.Unconditional.CompactEndCoverage.Fields, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.read_clock,
      `JainFirst.Unconditional.CompactEndCoverage.Fields, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.common_domain,
      `JainFirst.Unconditional.CompactEndCoverage.Fields, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.exists_fields,
      `JainFirst.Unconditional.CompactEndCoverage.Fields, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.physical,
      `JainFirst.Unconditional.CompactEndCoverage.Physical, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.physical_window,
      `JainFirst.Unconditional.CompactEndCoverage.Physical, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.window_chain,
      `JainFirst.Unconditional.CompactEndCoverage.Physical, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.zero_chain,
      `JainFirst.Unconditional.CompactEndCoverage.Physical, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.atPoint,
      `JainFirst.Unconditional.CompactEndCoverage.Core, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.symbolAt,
      `JainFirst.Unconditional.CompactEndCoverage.Core, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.factor_core,
      `JainFirst.Unconditional.CompactEndCoverage.Core, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.factor_extend,
      `JainFirst.Unconditional.CompactEndCoverage.Extend, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.joint_control,
      `JainFirst.Unconditional.CompactEndCoverage.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.Corrected,
      `JainFirst.Unconditional.CompactEndCoverage.Solve, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.solve_joint,
      `JainFirst.Unconditional.CompactEndCoverage.Solve, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.offset_decay,
      `JainFirst.Unconditional.CompactEndCoverage.Offset, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.Tail,
      `JainFirst.Unconditional.CompactEndCoverage.Tail, "inductive"),
    (`JainFirst.Unconditional.CompactEndCoverage.exists_tail,
      `JainFirst.Unconditional.CompactEndCoverage.Tail, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.Tail.length,
      `JainFirst.Unconditional.CompactEndCoverage.Tail, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.Tail.read,
      `JainFirst.Unconditional.CompactEndCoverage.Tail, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.readout_actual,
      `JainFirst.Unconditional.CompactEndCoverage.Coordinates, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.coordinates,
      `JainFirst.Unconditional.CompactEndCoverage.Coordinates, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.escape,
      `JainFirst.Unconditional.CompactEndCoverage.Normalize, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.normalize,
      `JainFirst.Unconditional.CompactEndCoverage.Normalize, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.density_of_limit,
      `JainFirst.Unconditional.CompactEndCoverage.Density, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.difference_jet,
      `JainFirst.Unconditional.CompactEndCoverage.Jets, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.recovered_zero,
      `JainFirst.Unconditional.CompactEndCoverage.Capture, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.capture_nearby,
      `JainFirst.Unconditional.CompactEndCoverage.Capture, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.away_from_pair,
      `JainFirst.Unconditional.CompactEndCoverage.Away, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.compact_near_ends,
      `JainFirst.Unconditional.CompactEndCoverage.Mass, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.centreMap,
      `JainFirst.Unconditional.CompactEndCoverage.Whole, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.centreEnergy,
      `JainFirst.Unconditional.CompactEndCoverage.Whole, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.whole,
      `JainFirst.Unconditional.CompactEndCoverage.Whole, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.Tail.Covers,
      `JainFirst.Unconditional.CompactEndCoverage.Coverage, "definition"),
    (`JainFirst.Unconditional.CompactEndCoverage.Tail.covers,
      `JainFirst.Unconditional.CompactEndCoverage.Coverage, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.end_coverage,
      `JainFirst.Unconditional.CompactEndCoverage.Coverage, "theorem"),
    (`JainFirst.Unconditional.CompactEndCoverage.paper_compact_end_coverage,
      `JainFirst.Unconditional.CompactEndCoverage.Paper, "theorem")]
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
    logInfo m!"COMPACT_END_COVERAGE_AXIOMS {row.compress}"
  logInfo m!"COMPACT_END_COVERAGE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
