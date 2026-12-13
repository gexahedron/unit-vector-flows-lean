module

public import JainFirst.Unconditional.CompactCompositionCoverage.Trace
import all JainFirst.Unconditional.CompactCompositionCoverage.Trace
public import JainFirst.Unconditional.CompactCompositionCoverage.Outer
import all JainFirst.Unconditional.CompactCompositionCoverage.Outer
public import JainFirst.Unconditional.CompactCompositionCoverage.Recovery
import all JainFirst.Unconditional.CompactCompositionCoverage.Recovery
public import JainFirst.Unconditional.CompactCompositionCoverage.Capture
import all JainFirst.Unconditional.CompactCompositionCoverage.Capture
public import JainFirst.Unconditional.CompactCompositionCoverage.Tail
import all JainFirst.Unconditional.CompactCompositionCoverage.Tail
public import JainFirst.Unconditional.CompactCompositionCoverage.Density
import all JainFirst.Unconditional.CompactCompositionCoverage.Density
public import JainFirst.Unconditional.CompactCompositionCoverage.Chord
import all JainFirst.Unconditional.CompactCompositionCoverage.Chord
public import JainFirst.Unconditional.CompactCompositionCoverage.Away
import all JainFirst.Unconditional.CompactCompositionCoverage.Away
public import JainFirst.Unconditional.CompactCompositionCoverage.Compare
import all JainFirst.Unconditional.CompactCompositionCoverage.Compare
public import JainFirst.Unconditional.CompactCompositionCoverage.Whole
import all JainFirst.Unconditional.CompactCompositionCoverage.Whole
public import JainFirst.Unconditional.CompactCompositionCoverage.Branch
import all JainFirst.Unconditional.CompactCompositionCoverage.Branch
public import JainFirst.Unconditional.CompactCompositionCoverage.Paper
import all JainFirst.Unconditional.CompactCompositionCoverage.Paper
import Lean

/-! Audit the compact composition coverage proof at the three bases of the paper. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactCompositionCoverage.composition_traces
#check @JainFirst.Unconditional.CompactCompositionCoverage.matched_jets
#check @JainFirst.Unconditional.CompactCompositionCoverage.outer_jets
#check @JainFirst.Unconditional.CompactCompositionCoverage.recovery
#check @JainFirst.Unconditional.CompactCompositionCoverage.actual_readout
#check @JainFirst.Unconditional.CompactCompositionCoverage.Captures
#check @JainFirst.Unconditional.CompactCompositionCoverage.late_capture
#check @JainFirst.Unconditional.CompactCompositionCoverage.Tail
#check @JainFirst.Unconditional.CompactCompositionCoverage.Tail.read
#check @JainFirst.Unconditional.CompactCompositionCoverage.Tail.unique
#check @JainFirst.Unconditional.CompactCompositionCoverage.rigid_tail
#check @JainFirst.Unconditional.CompactCompositionCoverage.profile_density
#check @JainFirst.Unconditional.CompactCompositionCoverage.read_chord
#check @JainFirst.Unconditional.CompactCompositionCoverage.paths
#check @JainFirst.Unconditional.CompactCompositionCoverage.complete
#check @JainFirst.Unconditional.CompactCompositionCoverage.away
#check @JainFirst.Unconditional.CompactCompositionCoverage.flowed_distance
#check @JainFirst.Unconditional.CompactCompositionCoverage.whole
#check @JainFirst.Unconditional.CompactCompositionCoverage.Tail.Covers
#check @JainFirst.Unconditional.CompactCompositionCoverage.Tail.covers
#check @JainFirst.Unconditional.CompactCompositionCoverage.composition_coverage
#check @JainFirst.Unconditional.CompactCompositionCoverage.paper_compact_composition_coverage

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactCompositionCoverage.Trace,
    `JainFirst.Unconditional.CompactCompositionCoverage.Outer,
    `JainFirst.Unconditional.CompactCompositionCoverage.Recovery,
    `JainFirst.Unconditional.CompactCompositionCoverage.Capture,
    `JainFirst.Unconditional.CompactCompositionCoverage.Tail,
    `JainFirst.Unconditional.CompactCompositionCoverage.Density,
    `JainFirst.Unconditional.CompactCompositionCoverage.Chord,
    `JainFirst.Unconditional.CompactCompositionCoverage.Away,
    `JainFirst.Unconditional.CompactCompositionCoverage.Compare,
    `JainFirst.Unconditional.CompactCompositionCoverage.Whole,
    `JainFirst.Unconditional.CompactCompositionCoverage.Branch,
    `JainFirst.Unconditional.CompactCompositionCoverage.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactCompositionCoverage.composition_traces,
      `JainFirst.Unconditional.CompactCompositionCoverage.Trace, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.matched_jets,
      `JainFirst.Unconditional.CompactCompositionCoverage.Outer, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.outer_jets,
      `JainFirst.Unconditional.CompactCompositionCoverage.Outer, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.recovery,
      `JainFirst.Unconditional.CompactCompositionCoverage.Recovery, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.actual_readout,
      `JainFirst.Unconditional.CompactCompositionCoverage.Capture, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.Captures,
      `JainFirst.Unconditional.CompactCompositionCoverage.Capture, "definition"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.late_capture,
      `JainFirst.Unconditional.CompactCompositionCoverage.Capture, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.Tail,
      `JainFirst.Unconditional.CompactCompositionCoverage.Tail, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.Tail.read,
      `JainFirst.Unconditional.CompactCompositionCoverage.Tail, "definition"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.Tail.unique,
      `JainFirst.Unconditional.CompactCompositionCoverage.Tail, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.rigid_tail,
      `JainFirst.Unconditional.CompactCompositionCoverage.Tail, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.profile_density,
      `JainFirst.Unconditional.CompactCompositionCoverage.Density, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.read_chord,
      `JainFirst.Unconditional.CompactCompositionCoverage.Chord, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.paths,
      `JainFirst.Unconditional.CompactCompositionCoverage.Away, "definition"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.complete,
      `JainFirst.Unconditional.CompactCompositionCoverage.Away, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.away,
      `JainFirst.Unconditional.CompactCompositionCoverage.Away, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.flowed_distance,
      `JainFirst.Unconditional.CompactCompositionCoverage.Compare, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.whole,
      `JainFirst.Unconditional.CompactCompositionCoverage.Whole, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.Tail.Covers,
      `JainFirst.Unconditional.CompactCompositionCoverage.Branch, "definition"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.Tail.covers,
      `JainFirst.Unconditional.CompactCompositionCoverage.Branch, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.composition_coverage,
      `JainFirst.Unconditional.CompactCompositionCoverage.Branch, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionCoverage.paper_compact_composition_coverage,
      `JainFirst.Unconditional.CompactCompositionCoverage.Paper, "theorem")]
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
    logInfo m!"COMPACT_COMPOSITION_COVERAGE_CHECKED_AXIOMS {row.compress}"
  logInfo m!"COMPACT_COMPOSITION_COVERAGE_CHECKED_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
