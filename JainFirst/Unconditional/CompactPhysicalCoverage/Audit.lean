module

public import JainFirst.Unconditional.CompactPhysicalCoverage.Control
import all JainFirst.Unconditional.CompactPhysicalCoverage.Control
public import JainFirst.Unconditional.CompactPhysicalCoverage.Near
import all JainFirst.Unconditional.CompactPhysicalCoverage.Near
public import JainFirst.Unconditional.CompactPhysicalCoverage.Cover
import all JainFirst.Unconditional.CompactPhysicalCoverage.Cover
import Lean

/-! Audit coverage of both compact breaking collars for coupled endpoint flows. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactPhysicalCoverage.carrier_compact
#check @JainFirst.Unconditional.CompactPhysicalCoverage.autonomous_complete
#check @JainFirst.Unconditional.CompactPhysicalCoverage.compact_close
#check @JainFirst.Unconditional.CompactPhysicalCoverage.jets_from_rates
#check @JainFirst.Unconditional.CompactPhysicalCoverage.member_jets
#check @JainFirst.Unconditional.CompactPhysicalCoverage.inclusion_isometry
#check @JainFirst.Unconditional.CompactPhysicalCoverage.negative_nearby
#check @JainFirst.Unconditional.CompactPhysicalCoverage.positive_nearby
#check @JainFirst.Unconditional.CompactPhysicalCoverage.negative_physical_coverage
#check @JainFirst.Unconditional.CompactPhysicalCoverage.positive_physical_coverage

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactPhysicalCoverage.Control,
    `JainFirst.Unconditional.CompactPhysicalCoverage.Near,
    `JainFirst.Unconditional.CompactPhysicalCoverage.Cover]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactPhysicalCoverage.carrier_compact,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Control, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.autonomous_complete,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Control, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.compact_close,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Control, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.jets_from_rates,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Control, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.member_jets,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Control, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.inclusion_isometry,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Near, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.negative_nearby,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Near, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.positive_nearby,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Near, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.negative_physical_coverage,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Cover, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCoverage.positive_physical_coverage,
      `JainFirst.Unconditional.CompactPhysicalCoverage.Cover, "theorem")]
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
    logInfo m!"COMPACT_PHYSICAL_COVERAGE_AXIOMS {row.compress}"
  logInfo m!"COMPACT_PHYSICAL_COVERAGE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
