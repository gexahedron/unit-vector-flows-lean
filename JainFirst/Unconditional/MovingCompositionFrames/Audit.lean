module

public import JainFirst.Unconditional.MovingCompositionFrames.Retained
import all JainFirst.Unconditional.MovingCompositionFrames.Retained
public import JainFirst.Unconditional.MovingCompositionFrames.Admission
import all JainFirst.Unconditional.MovingCompositionFrames.Admission
public import JainFirst.Unconditional.MovingCompositionFrames.Values
import all JainFirst.Unconditional.MovingCompositionFrames.Values
public import JainFirst.Unconditional.MovingCompositionFrames.Bounds
import all JainFirst.Unconditional.MovingCompositionFrames.Bounds
public import JainFirst.Unconditional.MovingCompositionFrames.Application
import all JainFirst.Unconditional.MovingCompositionFrames.Application
import Lean

/-! Audit the frame construction on the actual finite family of moving compositions. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingEquation
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_frames_nonempty
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingSelection
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_selection_exists
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.radius
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.smooth
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.value
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.jet
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.control
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.at_length
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingSelection.splices
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingSelection.common
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_frames

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingCompositionFrames.Retained,
    `JainFirst.Unconditional.MovingCompositionFrames.Admission,
    `JainFirst.Unconditional.MovingCompositionFrames.Values,
    `JainFirst.Unconditional.MovingCompositionFrames.Bounds,
    `JainFirst.Unconditional.MovingCompositionFrames.Application]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingEquation,
      `JainFirst.Unconditional.MovingCompositionFrames.Retained, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames,
      `JainFirst.Unconditional.MovingCompositionFrames.Retained, "inductive"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_frames_nonempty,
      `JainFirst.Unconditional.MovingCompositionFrames.Admission, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingSelection,
      `JainFirst.Unconditional.MovingCompositionFrames.Values, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_selection_exists,
      `JainFirst.Unconditional.MovingCompositionFrames.Values, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.radius,
      `JainFirst.Unconditional.MovingCompositionFrames.Values, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.smooth,
      `JainFirst.Unconditional.MovingCompositionFrames.Values, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.value,
      `JainFirst.Unconditional.MovingCompositionFrames.Values, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.jet,
      `JainFirst.Unconditional.MovingCompositionFrames.Values, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.control,
      `JainFirst.Unconditional.MovingCompositionFrames.Bounds, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.at_length,
      `JainFirst.Unconditional.MovingCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingSelection.splices,
      `JainFirst.Unconditional.MovingCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingSelection.common,
      `JainFirst.Unconditional.MovingCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_frames,
      `JainFirst.Unconditional.MovingCompositionFrames.Application, "theorem")]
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
    logInfo m!"MOVING_COMPOSITION_FRAMES_AXIOMS {row.compress}"
  logInfo m!"MOVING_COMPOSITION_FRAMES_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
