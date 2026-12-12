module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentration
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentration
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Gradient
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Gradient
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Extract
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Extract
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Tame
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Tame
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Bounds
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Bounds
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Window
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Window
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Upgrade
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Upgrade
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Projection
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Projection
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Passage
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Passage
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Offsets
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Offsets
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Middle
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Middle
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Application
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Application
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Graph
import all JainFirst.Unconditional.CompactHomotopyEquationPassage.Graph
import Lean

/-! Audit the selected compact equations, physical chart derivatives and exact canonical limits. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.translated_mass
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_concentration_selection
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_gradient_subwindow
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_gradient_compact
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_values
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentrates
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.recentered
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.native_values
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.translated
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.shifted_agrees
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.translated_agrees
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.translated_zero
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.CoefficientLimit
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.CoefficientLimit.subseq
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.coefficient_limit_constant
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_smooth
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_derivative
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.physical_equation_iff
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_equation_iff
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.SmoothJets
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.real_jets
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.graph_limit_equation
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.tame_window_jets
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_values
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_gradient
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.physical_window_jets
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_jets
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.physical_limit
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.NativeLimit
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.native_passage
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_limit
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.exterior_limit
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.off_core
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.forward_limit
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.reverse_limit
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.offset_subsequence
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.middle_windows
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.middle_bounded
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.middle_escaping
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.canonical_reading
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.AllPassages
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.of_small_energy
#check @JainFirst.Unconditional.CompactHomotopyEquationPassage.selected_compact_equation_passage

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentration,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Gradient,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Extract,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Tame,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Bounds,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Window,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Upgrade,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Projection,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Passage,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Offsets,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Middle,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Application,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.Graph]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.translated_mass,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentration, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_concentration_selection,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentration, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_gradient_subwindow,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Gradient, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_gradient_compact,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Gradient, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.varying_values,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Gradient, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentrates,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Extract, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.recentered,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Extract, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.native_values,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Extract, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.translated,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.shifted_agrees,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.translated_agrees,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.translated_zero,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.CoefficientLimit,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.CoefficientLimit.subseq,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.coefficient_limit_constant,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_smooth,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_derivative,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.physical_equation_iff,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_equation_iff,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Lift, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.SmoothJets,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.real_jets,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.graph_limit_equation,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Jets, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.tame_window_jets,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Tame, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_values,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_gradient,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.physical_window_jets,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Window, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.lifted_jets,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Upgrade, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.physical_limit,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Projection, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.NativeLimit,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Passage, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.native_passage,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Passage, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_limit,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.exterior_limit,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.off_core,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.forward_limit,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.reverse_limit,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.offset_subsequence,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Offsets, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.middle_windows,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Middle, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.middle_bounded,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Middle, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.middle_escaping,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Middle, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.canonical_reading,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.AllPassages,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Application, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.of_small_energy,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Application, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.selected_compact_equation_passage,
      `JainFirst.Unconditional.CompactHomotopyEquationPassage.Graph, "theorem")]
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
    logInfo m!"COMPACT_EQUATION_PASSAGE_AXIOMS {row.compress}"
  logInfo m!"COMPACT_EQUATION_PASSAGE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
