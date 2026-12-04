module

public import JainFirst.Pairwise.NativeCylindricalDiagonalCounts
import all JainFirst.Pairwise.NativeCylindricalDiagonalBoundary
import all JainFirst.Pairwise.NativeCylindricalDiagonalRigidity
import all JainFirst.Pairwise.NativeCylindricalDiagonalExclusion
import all JainFirst.Pairwise.NativeCylindricalDiagonalGeometry
import all JainFirst.Pairwise.NativeCylindricalDiagonalActual
import all JainFirst.Pairwise.NativeCylindricalDiagonalCounts
import Lean

/-!
# Exhaustive declaration-origin audit for cylindrical diagonal geometry

Every declaration emitted by all six source modules, including private and
generated helpers, is checked against Lean's standard three logical axioms.
The audit rejects missing or empty source modules as well as added axioms.
-/

#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.closed_projected_cr
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.lower_graph_normal_derivative
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.lower_graph_monotone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.lower_graph_antitone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.native_projected_cr
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.native_lower_graph_monotone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.native_lower_graph_antitone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.compactified_lower_end_order
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.compactified_lower_end_order_antitone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.compactified_lower_constant
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.native_projected_end_order
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.native_projected_end_order_below
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.native_same_end_lower_constant
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.native_same_end_constant_projection
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.graph_le_im_of_notMem
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.interior_graph_le_im
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.compactified_graph_le_im
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.compactified_im_le_graph
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.exteriorRegion
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.exteriorRegion_isOpen
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.profile_antitone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incomingProfile_antitone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoingProfile_antitone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incomingProfile_differentiable
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoingProfile_differentiable
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incomingProfile_central
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoingProfile_central
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incomingGraph_exterior
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoingGraph_exterior
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.below_incoming_exterior
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.above_outgoing_exterior
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_trace_forbidden_height
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoing_trace_forbidden_height
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_image_above
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_boundary_monotone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_end_order
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_negative_le_positive
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_same_end_lower_constant
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_same_end_constant_projection
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_chord_crossing
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_torus_to_antidiagonal_empty
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoing_image_below
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoing_boundary_antitone
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoing_chord_crossing
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoing_constant_projection
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.outgoing_projection_eq_crossing
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.nativeIsolatedMatrix
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.increasingIsolatedMatrix
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.increasingIsolatedMatrix_eq_transpose
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.increasingIsolatedMatrix_eq_zero_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.stageIncreasingMatrix
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.stageIncreasingMatrix_eq_transpose
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.stageIncreasingMatrix_eq_zero_iff
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_forbidden_isolated_empty
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_forbidden_weighted_count_zero
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_native_forbidden_entry
#print axioms JainFirst.Pairwise.NativeCylindricalDiagonal.incoming_paper_forbidden_entry

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.NativeCylindricalDiagonalBoundary,
    `JainFirst.Pairwise.NativeCylindricalDiagonalRigidity,
    `JainFirst.Pairwise.NativeCylindricalDiagonalExclusion,
    `JainFirst.Pairwise.NativeCylindricalDiagonalGeometry,
    `JainFirst.Pairwise.NativeCylindricalDiagonalActual,
    `JainFirst.Pairwise.NativeCylindricalDiagonalCounts]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in mods do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Cylindrical diagonal source module was not imported: {moduleName}"
    let names := env.constants.fold (init := #[]) fun acc name _ ↦
      match env.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
    if names.isEmpty then
      throwError m!"Cylindrical diagonal audit found no declarations: {moduleName}"
    for name in names do
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError m!"Unexpected axiom in {name}: {axiomName}"
    logInfo m!"Cylindrical diagonal audit passed: {moduleName}: {names.size} declarations."
