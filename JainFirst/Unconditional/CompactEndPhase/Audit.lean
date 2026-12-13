module

public import JainFirst.Unconditional.CompactEndPhase.Component
import all JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.CompactEndPhase.Matrices
import all JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndPhase.Window
import all JainFirst.Unconditional.CompactEndPhase.Window
public import JainFirst.Unconditional.CompactEndPhase.Reference
import all JainFirst.Unconditional.CompactEndPhase.Reference
public import JainFirst.Unconditional.CompactEndPhase.Pullback
import all JainFirst.Unconditional.CompactEndPhase.Pullback
public import JainFirst.Unconditional.CompactEndPhase.Paper
import all JainFirst.Unconditional.CompactEndPhase.Paper
import Lean

/-! Audit of the normalized compact end translation phase on the original weighted source. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactEndResidual.Breaking.orbitInput
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.orbitOutput
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.orbit
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.phaseShift
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.late_component
#check @JainFirst.Unconditional.CompactEndPhase.left_matrix
#check @JainFirst.Unconditional.CompactEndPhase.right_matrix
#check @JainFirst.Unconditional.CompactEndPhase.matched_matrix
#check @JainFirst.Unconditional.CompactEndPhase.matched_tube
#check @JainFirst.Unconditional.CompactEndPhase.FixedTest
#check @JainFirst.Unconditional.CompactEndPhase.fixed_test
#check @JainFirst.Unconditional.CompactEndPhase.FixedTest.functional
#check @JainFirst.Unconditional.CompactEndPhase.FixedTest.nonzero
#check @JainFirst.Unconditional.CompactEndPhase.FixedTest.kernel
#check @JainFirst.Unconditional.CompactEndPhase.FixedTest.pullback
#check @JainFirst.Unconditional.CompactEndPhase.FixedTest.joint_pullback
#check @JainFirst.Unconditional.CompactEndPhase.paper_compact_end_phase

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactEndPhase.Component,
    `JainFirst.Unconditional.CompactEndPhase.Matrices,
    `JainFirst.Unconditional.CompactEndPhase.Window,
    `JainFirst.Unconditional.CompactEndPhase.Reference,
    `JainFirst.Unconditional.CompactEndPhase.Pullback,
    `JainFirst.Unconditional.CompactEndPhase.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.orbitInput,
      `JainFirst.Unconditional.CompactEndPhase.Component, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.orbitOutput,
      `JainFirst.Unconditional.CompactEndPhase.Component, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.orbit,
      `JainFirst.Unconditional.CompactEndPhase.Component, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.phaseShift,
      `JainFirst.Unconditional.CompactEndPhase.Component, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.late_component,
      `JainFirst.Unconditional.CompactEndPhase.Component, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.left_matrix,
      `JainFirst.Unconditional.CompactEndPhase.Matrices, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.right_matrix,
      `JainFirst.Unconditional.CompactEndPhase.Matrices, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.matched_matrix,
      `JainFirst.Unconditional.CompactEndPhase.Window, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.matched_tube,
      `JainFirst.Unconditional.CompactEndPhase.Window, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.FixedTest,
      `JainFirst.Unconditional.CompactEndPhase.Reference, "inductive"),
    (`JainFirst.Unconditional.CompactEndPhase.fixed_test,
      `JainFirst.Unconditional.CompactEndPhase.Reference, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.FixedTest.functional,
      `JainFirst.Unconditional.CompactEndPhase.Pullback, "definition"),
    (`JainFirst.Unconditional.CompactEndPhase.FixedTest.nonzero,
      `JainFirst.Unconditional.CompactEndPhase.Pullback, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.FixedTest.kernel,
      `JainFirst.Unconditional.CompactEndPhase.Pullback, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.FixedTest.pullback,
      `JainFirst.Unconditional.CompactEndPhase.Pullback, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.FixedTest.joint_pullback,
      `JainFirst.Unconditional.CompactEndPhase.Pullback, "theorem"),
    (`JainFirst.Unconditional.CompactEndPhase.paper_compact_end_phase,
      `JainFirst.Unconditional.CompactEndPhase.Paper, "theorem")]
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
    logInfo m!"COMPACT_END_PHASE_AXIOMS {row.compress}"
  logInfo m!"COMPACT_END_PHASE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
