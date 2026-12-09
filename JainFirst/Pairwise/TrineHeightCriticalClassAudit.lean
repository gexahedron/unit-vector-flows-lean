module

public import JainFirst.Pairwise.TrineHeightCriticalClassConservation
import all JainFirst.Pairwise.TrineHeightCriticalClassBody
import all JainFirst.Pairwise.TrineHeightCriticalClassSource
import all JainFirst.Pairwise.TrineHeightCriticalClassMass
import all JainFirst.Pairwise.TrineHeightCriticalClassMeanValue
import all JainFirst.Pairwise.TrineHeightCriticalClassGradient
import all JainFirst.Pairwise.TrineHeightCriticalClassShell
import all JainFirst.Pairwise.TrineHeightCriticalClassShellSource
import all JainFirst.Pairwise.TrineHeightCriticalClassGauge
import all JainFirst.Pairwise.TrineHeightCriticalClassAnchor
import all JainFirst.Pairwise.TrineHeightCriticalClassRadial
import all JainFirst.Pairwise.TrineHeightCriticalClassRectangle
import all JainFirst.Pairwise.TrineHeightCriticalClassRescaling
import all JainFirst.Pairwise.TrineHeightCriticalClassAttachment
import all JainFirst.Pairwise.TrineHeightCriticalClass
import all JainFirst.Pairwise.TrineHeightCriticalWeight
import all JainFirst.Pairwise.TrineHeightCriticalClassConservation
import Lean

/-! Exhaustive origin audit of the physical critical neck, original source class,
native coefficient, and full compact-square body. -/

#check @JainFirst.Pairwise.TrineAmbient.trineHeight_critical_compact_body_of_exterior_mass
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstBubble_compact_body
#check @JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_fixedFootprint_uniform_small_complement
#check @JainFirst.StripCompactness.PhysicalFirstBubbleWitness.disc_rescaling_convergence
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstDisc_node_of_neck
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstDisc_source_class_of_neck
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstDisc_source_nativeWeight_of_neck
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstDisc_neckControl
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstDisc_source_class
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstDisc_source_nativeWeight
#check @JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.physicalFirstDisc_full_conservation

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightCriticalClassBody,
    `JainFirst.Pairwise.TrineHeightCriticalClassSource,
    `JainFirst.Pairwise.TrineHeightCriticalClassMass,
    `JainFirst.Pairwise.TrineHeightCriticalClassMeanValue,
    `JainFirst.Pairwise.TrineHeightCriticalClassGradient,
    `JainFirst.Pairwise.TrineHeightCriticalClassShell,
    `JainFirst.Pairwise.TrineHeightCriticalClassShellSource,
    `JainFirst.Pairwise.TrineHeightCriticalClassGauge,
    `JainFirst.Pairwise.TrineHeightCriticalClassAnchor,
    `JainFirst.Pairwise.TrineHeightCriticalClassRadial,
    `JainFirst.Pairwise.TrineHeightCriticalClassRectangle,
    `JainFirst.Pairwise.TrineHeightCriticalClassRescaling,
    `JainFirst.Pairwise.TrineHeightCriticalClassAttachment,
    `JainFirst.Pairwise.TrineHeightCriticalClass,
    `JainFirst.Pairwise.TrineHeightCriticalWeight,
    `JainFirst.Pairwise.TrineHeightCriticalClassConservation]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Critical class audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun name ↦ env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]! == moduleName) do
      throwError m!"Critical class audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let moduleName := env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_CRITICAL_CLASS49_AXIOMS {row.compress}"
  logInfo m!"Critical physical-neck and source-conservation audit passed for {names.size} declarations."
