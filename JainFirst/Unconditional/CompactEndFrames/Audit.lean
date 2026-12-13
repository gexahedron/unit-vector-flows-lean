module

public import JainFirst.Unconditional.CompactEndFrames.Joint
import all JainFirst.Unconditional.CompactEndFrames.Joint
public import JainFirst.Unconditional.CompactEndFrames.Restored
import all JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndFrames.Equation
import all JainFirst.Unconditional.CompactEndFrames.Equation
public import JainFirst.Unconditional.CompactEndFrames.Sections
import all JainFirst.Unconditional.CompactEndFrames.Sections
public import JainFirst.Unconditional.CompactEndFrames.Shift
import all JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.CompactEndFrames.Translate
import all JainFirst.Unconditional.CompactEndFrames.Translate
public import JainFirst.Unconditional.CompactEndFrames.Pieces
import all JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.CompactEndFrames.Family
import all JainFirst.Unconditional.CompactEndFrames.Family
public import JainFirst.Unconditional.CompactEndFrames.Construct
import all JainFirst.Unconditional.CompactEndFrames.Construct
public import JainFirst.Unconditional.CompactEndFrames.Selected
import all JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndFrames.Paper
import all JainFirst.Unconditional.CompactEndFrames.Paper
import Lean

/-! Audit the moving parameter in the compact end equations at all three selected bases. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.NativeInterface.V2.SpatialStripTube.exists_restored_compact_family
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.compact_restored_at_interior_neck
#check @JainFirst.Unconditional.CompactEndFrames.Increment
#check @JainFirst.Unconditional.CompactEndFrames.uniform_sections
#check @JainFirst.Unconditional.CompactEndFrames.negative_shift
#check @JainFirst.Unconditional.CompactEndFrames.positive_shift
#check @JainFirst.Unconditional.CompactEndFrames.FollowsShift
#check @JainFirst.Unconditional.CompactEndFrames.translate_frame
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.chord
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.input
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.output
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.left
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.right
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.translation
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.chart
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.piece_bounds
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.pieces
#check @JainFirst.Unconditional.CompactEndResidual.Breaking.preglue_geometry
#check @JainFirst.Unconditional.CompactEndFrames.Restored
#check @JainFirst.Unconditional.CompactEndFrames.AtLength
#check @JainFirst.Unconditional.CompactEndFrames.Family
#check @JainFirst.Unconditional.CompactEndFrames.family_of_embeddings
#check @JainFirst.Unconditional.CompactEndFrames.nonempty_family
#check @JainFirst.Unconditional.CompactEndFrames.Family.equation
#check @JainFirst.Unconditional.CompactEndFrames.Family.joint
#check @JainFirst.Unconditional.CompactEndFrames.Family.radius
#check @JainFirst.Unconditional.CompactEndFrames.Family.jet
#check @JainFirst.Unconditional.CompactEndFrames.Family.smooth
#check @JainFirst.Unconditional.CompactEndFrames.Family.physical
#check @JainFirst.Unconditional.CompactEndFrames.Family.at_zero_increment
#check @JainFirst.Unconditional.CompactEndFrames.Family.interior
#check @JainFirst.Unconditional.CompactEndFrames.paper_compact_end_frames

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactEndFrames.Joint,
    `JainFirst.Unconditional.CompactEndFrames.Restored,
    `JainFirst.Unconditional.CompactEndFrames.Equation,
    `JainFirst.Unconditional.CompactEndFrames.Sections,
    `JainFirst.Unconditional.CompactEndFrames.Shift,
    `JainFirst.Unconditional.CompactEndFrames.Translate,
    `JainFirst.Unconditional.CompactEndFrames.Pieces,
    `JainFirst.Unconditional.CompactEndFrames.Family,
    `JainFirst.Unconditional.CompactEndFrames.Construct,
    `JainFirst.Unconditional.CompactEndFrames.Selected,
    `JainFirst.Unconditional.CompactEndFrames.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.NativeInterface.V2.SpatialStripTube.exists_restored_compact_family,
      `JainFirst.Unconditional.CompactEndFrames.Joint, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compact_restored_at_interior_neck,
      `JainFirst.Unconditional.CompactEndFrames.Restored, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Increment,
      `JainFirst.Unconditional.CompactEndFrames.Equation, "inductive"),
    (`JainFirst.Unconditional.CompactEndFrames.uniform_sections,
      `JainFirst.Unconditional.CompactEndFrames.Sections, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.negative_shift,
      `JainFirst.Unconditional.CompactEndFrames.Shift, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.positive_shift,
      `JainFirst.Unconditional.CompactEndFrames.Shift, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.FollowsShift,
      `JainFirst.Unconditional.CompactEndFrames.Translate, "definition"),
    (`JainFirst.Unconditional.CompactEndFrames.translate_frame,
      `JainFirst.Unconditional.CompactEndFrames.Translate, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.chord,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.input,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.output,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.left,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.right,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.translation,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.chart,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "definition"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.piece_bounds,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.pieces,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "theorem"),
    (`JainFirst.Unconditional.CompactEndResidual.Breaking.preglue_geometry,
      `JainFirst.Unconditional.CompactEndFrames.Pieces, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Restored,
      `JainFirst.Unconditional.CompactEndFrames.Family, "definition"),
    (`JainFirst.Unconditional.CompactEndFrames.AtLength,
      `JainFirst.Unconditional.CompactEndFrames.Family, "inductive"),
    (`JainFirst.Unconditional.CompactEndFrames.Family,
      `JainFirst.Unconditional.CompactEndFrames.Family, "inductive"),
    (`JainFirst.Unconditional.CompactEndFrames.family_of_embeddings,
      `JainFirst.Unconditional.CompactEndFrames.Construct, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.nonempty_family,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.equation,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "definition"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.joint,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "definition"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.radius,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.jet,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.smooth,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.physical,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.at_zero_increment,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.Family.interior,
      `JainFirst.Unconditional.CompactEndFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactEndFrames.paper_compact_end_frames,
      `JainFirst.Unconditional.CompactEndFrames.Paper, "theorem")]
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
    logInfo m!"COMPACT_END_FRAMES_AXIOMS {row.compress}"
  logInfo m!"COMPACT_END_FRAMES_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
