module

public import JainFirst.Unconditional.FixedContinuationCoverage.Capture
import all JainFirst.Unconditional.FixedContinuationCoverage.Capture
public import JainFirst.Unconditional.FixedContinuationCoverage.Return
import all JainFirst.Unconditional.FixedContinuationCoverage.Return
public import JainFirst.Unconditional.FixedContinuationCoverage.Visit
import all JainFirst.Unconditional.FixedContinuationCoverage.Visit
public import JainFirst.Unconditional.FixedContinuationCoverage.Signed
import all JainFirst.Unconditional.FixedContinuationCoverage.Signed
public import JainFirst.Unconditional.FixedContinuationCoverage.Supplied
import all JainFirst.Unconditional.FixedContinuationCoverage.Supplied
public import JainFirst.Unconditional.FixedContinuationCoverage.Compact
import all JainFirst.Unconditional.FixedContinuationCoverage.Compact
public import JainFirst.Unconditional.FixedContinuationCoverage.Moving
import all JainFirst.Unconditional.FixedContinuationCoverage.Moving
public import JainFirst.Unconditional.FixedContinuationCoverage.Paper
import all JainFirst.Unconditional.FixedContinuationCoverage.Paper
public import JainFirst.Unconditional.FixedContinuationCoverage.Choose
import all JainFirst.Unconditional.FixedContinuationCoverage.Choose
import Lean

/-! Check both signs of breaking on the fixed comparisons and the common chosen family. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.FixedContinuationCoverage.SameSlice
#check @JainFirst.Unconditional.FixedContinuationCoverage.corrected
#check @JainFirst.Unconditional.FixedContinuationCoverage.capture_nearby
#check @JainFirst.Unconditional.FixedContinuationCoverage.signedShift
#check @JainFirst.Unconditional.FixedContinuationCoverage.normalized_necks
#check @JainFirst.Unconditional.FixedContinuationCoverage.VisitsTail
#check @JainFirst.Unconditional.FixedContinuationCoverage.visits_tail
#check @JainFirst.Unconditional.FixedContinuationCoverage.Covers
#check @JainFirst.Unconditional.FixedContinuationCoverage.negative_coverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.positive_coverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.suppliedAt
#check @JainFirst.Unconditional.FixedContinuationCoverage.suppliedAt_phase
#check @JainFirst.Unconditional.FixedContinuationCoverage.CompactCoverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.compact_coverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.MovingCoverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.moving_coverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.PaperCoverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.paper_coverage
#check @JainFirst.Unconditional.FixedContinuationCoverage.choose_covered

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.FixedContinuationCoverage.Capture,
    `JainFirst.Unconditional.FixedContinuationCoverage.Return,
    `JainFirst.Unconditional.FixedContinuationCoverage.Visit,
    `JainFirst.Unconditional.FixedContinuationCoverage.Signed,
    `JainFirst.Unconditional.FixedContinuationCoverage.Supplied,
    `JainFirst.Unconditional.FixedContinuationCoverage.Compact,
    `JainFirst.Unconditional.FixedContinuationCoverage.Moving,
    `JainFirst.Unconditional.FixedContinuationCoverage.Paper,
    `JainFirst.Unconditional.FixedContinuationCoverage.Choose]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.FixedContinuationCoverage.SameSlice,
      `JainFirst.Unconditional.FixedContinuationCoverage.Capture, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.corrected,
      `JainFirst.Unconditional.FixedContinuationCoverage.Capture, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.capture_nearby,
      `JainFirst.Unconditional.FixedContinuationCoverage.Capture, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.signedShift,
      `JainFirst.Unconditional.FixedContinuationCoverage.Return, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.normalized_necks,
      `JainFirst.Unconditional.FixedContinuationCoverage.Return, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.VisitsTail,
      `JainFirst.Unconditional.FixedContinuationCoverage.Visit, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.visits_tail,
      `JainFirst.Unconditional.FixedContinuationCoverage.Visit, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.Covers,
      `JainFirst.Unconditional.FixedContinuationCoverage.Signed, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.negative_coverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Signed, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.positive_coverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Signed, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.suppliedAt,
      `JainFirst.Unconditional.FixedContinuationCoverage.Supplied, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.suppliedAt_phase,
      `JainFirst.Unconditional.FixedContinuationCoverage.Supplied, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.CompactCoverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Compact, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.compact_coverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Compact, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.MovingCoverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Moving, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.moving_coverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Moving, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.PaperCoverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Paper, "definition"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.paper_coverage,
      `JainFirst.Unconditional.FixedContinuationCoverage.Paper, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationCoverage.choose_covered,
      `JainFirst.Unconditional.FixedContinuationCoverage.Choose, "theorem")]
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
    logInfo m!"FIXED_CONTINUATION_COVERAGE_AXIOMS {row.compress}"
  logInfo m!"FIXED_CONTINUATION_COVERAGE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
