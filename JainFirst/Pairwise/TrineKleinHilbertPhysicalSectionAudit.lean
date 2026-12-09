module

public import JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter
import all JainFirst.Native.SpatialRelativeWeakEquation
import all JainFirst.Pairwise.TrineHeightFrozenEndGraphs
import all JainFirst.Pairwise.TrineSpatialFrozenWindow
import all JainFirst.Pairwise.TrineKleinHilbertActionSupport
import all JainFirst.Pairwise.TrineKleinHilbertPhysicalSection
import all JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter
import Lean

/-! Audit every declaration from the concrete frozen-window, completed
physical-section and symmetric universal-derivative modules by its origin. -/

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialRelativeSection_zero_weakEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialRelativeSection_zero_weakEquation

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_physicalJointSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatial_physicalJointSection

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineHeight_endGraphs_mem_frozenOpenRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineHeight_endGraphs_mem_frozenOpenRegion

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbert_currentSmoothAmbientActions_withTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbert_currentSmoothAmbientActions_withTail

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbert_physicalJointSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbert_physicalJointSection

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineKleinHilbert_universalDerivative_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineKleinHilbert_universalDerivative_surjective

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.SpatialRelativeWeakEquation,
    `JainFirst.Pairwise.TrineHeightFrozenEndGraphs,
    `JainFirst.Pairwise.TrineSpatialFrozenWindow,
    `JainFirst.Pairwise.TrineKleinHilbertActionSupport,
    `JainFirst.Pairwise.TrineKleinHilbertPhysicalSection,
    `JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Physical Hilbert section audit did not import {moduleName}"
  if names.isEmpty then
    throwError m!"Physical Hilbert section audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Physical Hilbert section and universal derivative audit passed for {names.size} declarations."
