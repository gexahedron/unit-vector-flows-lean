module

public import JainFirst.Pairwise.TrineHeightCriticalNodeHomogeneous
public import JainFirst.Pairwise.TrineHeightCriticalNodeConfinement
public import JainFirst.Pairwise.TrineHeightCriticalNeckMass
public import JainFirst.Pairwise.TrineHeightCriticalNeckGraph
public import JainFirst.Pairwise.TrineHeightCriticalNeckSmallImage
import all JainFirst.Pairwise.TrineHeightCriticalNodeConfinement
import all JainFirst.Pairwise.TrineHeightCriticalNeckMass
import all JainFirst.Pairwise.TrineHeightCriticalNeckMeanValue
import all JainFirst.Pairwise.TrineHeightCriticalNeckBoundaryDecay
import all JainFirst.Pairwise.TrineHeightCriticalNeckPointwise
import all JainFirst.Pairwise.TrineHeightCriticalNeckOscillation
import all JainFirst.Pairwise.TrineHeightCriticalNeckEstimate
import all JainFirst.Pairwise.TrineHeightCriticalNeckGraph
import all JainFirst.Pairwise.TrineHeightCriticalNeckSmallImage
import all JainFirst.Pairwise.TrineHeightCriticalChartTransport
import all JainFirst.Pairwise.TrineHeightCriticalChartTransportStrip
import all JainFirst.Pairwise.TrineHeightCriticalChartTransportHamiltonian
import all JainFirst.Pairwise.TrineHeightCriticalNeckAnnularArea
import all JainFirst.Pairwise.TrineHeightCriticalNodeSource
import all JainFirst.Pairwise.TrineHeightCriticalNodeHomogeneous
import Lean

/-! Exhaustive audit of original critical mass, closed boundary-neck analysis, physical area transport and the actual homogeneous whole-neck producer. -/

/-- info: 'JainFirst.StripCompactness.PhysicalFirstBubbleWitness.complement_mass_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.PhysicalFirstBubbleWitness.complement_mass_tendsto_zero

/-- info: 'JainFirst.StripCompactness.halfAnnulus_norm_sub_le_of_weighted_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.halfAnnulus_norm_sub_le_of_weighted_derivative_bound

/-- info: 'JainFirst.StripCompactness.exists_uniform_boundary_meanValue_of_tendstoContDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_boundary_meanValue_of_tendstoContDiffAt

/-- info: 'JainFirst.StripCompactness.exists_uniform_halfAnnulus_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_halfAnnulus_pointwise

/-- info: 'JainFirst.StripCompactness.exists_uniform_halfAnnulus_oscillation_of_tendstoContDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_halfAnnulus_oscillation_of_tendstoContDiffAt

/-- info: 'JainFirst.StripCompactness.exists_uniform_sourceDependent_halfAnnulus_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_sourceDependent_halfAnnulus_oscillation

/-- info: 'JainFirst.StripCompactness.exists_uniform_sourceDependent_halfAnnulus_smallImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.exists_uniform_sourceDependent_halfAnnulus_smallImage

/-- info: 'JainFirst.StripCompactness.halfAnnulus_mapsTo_ball_of_shell_and_confined_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.halfAnnulus_mapsTo_ball_of_shell_and_confined_middle

/-- info: 'JainFirst.sourceDependent_lagrangianBoundaryChart_halfPlane_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.sourceDependent_lagrangianBoundaryChart_halfPlane_transport

/-- info: 'JainFirst.Floer.V4.chordFlowStraightened_boundaryAffine_unit_area_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.chordFlowStraightened_boundaryAffine_unit_area_integral

/-- info: 'JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_homogeneous_annulus_area_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.PhysicalFirstBubbleWitness.exists_homogeneous_annulus_area_small

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.homogeneousSource_neck_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.homogeneousSource_neck_small

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightCriticalChartTransport,
    `JainFirst.Pairwise.TrineHeightCriticalChartTransportStrip,
    `JainFirst.Pairwise.TrineHeightCriticalChartTransportHamiltonian,
    `JainFirst.Pairwise.TrineHeightCriticalNeckAnnularArea,
    `JainFirst.Pairwise.TrineHeightCriticalNodeSource,
    `JainFirst.Pairwise.TrineHeightCriticalNodeHomogeneous,

    `JainFirst.Pairwise.TrineHeightCriticalNodeConfinement,
    `JainFirst.Pairwise.TrineHeightCriticalNeckMass,
    `JainFirst.Pairwise.TrineHeightCriticalNeckMeanValue,
    `JainFirst.Pairwise.TrineHeightCriticalNeckBoundaryDecay,
    `JainFirst.Pairwise.TrineHeightCriticalNeckPointwise,
    `JainFirst.Pairwise.TrineHeightCriticalNeckOscillation,
    `JainFirst.Pairwise.TrineHeightCriticalNeckEstimate,
    `JainFirst.Pairwise.TrineHeightCriticalNeckGraph,
    `JainFirst.Pairwise.TrineHeightCriticalNeckSmallImage]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Critical-neck audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Critical-neck audit found no declarations"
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
    logInfo m!"TRINE_CRITICAL_NECK49_AXIOMS {row.compress}"
  logInfo m!"Original critical mass and boundary-neck audit passed for {names.size} declarations."
