module

import JainFirst.Unconditional.CylindricalRegularity.Aligned.Main
import JainFirst.Unconditional.CylindricalRegularity.Main
import JainFirst.Unconditional.CylindricalRegularity.StationaryMain
import JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm
import JainFirst.Pairwise.NativeCylindricalRetainedDiagonalTransfer

/-!
# Enforced standard-three axiom audit and joint-import check

1. Joint-import check: imports `CylindricalRegularity.Aligned.Main` together with
   `CylindricalRegularity.Main`, `CylindricalRegularity.StationaryMain`,
   `CylindricalAlignedMembers.Fredholm`, and `NativeCylindricalRetainedDiagonalTransfer`
   in one module to rule out any local-instance name collisions.
2. Enforced `#guard_msgs` standard-three axiom guards covering 100% of public
   declarations across `Aligned/Interfaces.lean`, `Aligned/Stationary.lean`,
   `Aligned/Cross.lean`, and `Aligned/Main.lean`.
-/

namespace JainFirst.Unconditional.CylindricalRegularity.Aligned.Audit

/-! ## Aligned/Interfaces.lean -/

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.physicalSections_of_uniformStripFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.physicalSections_of_uniformStripFamily

/-! ## Aligned/Stationary.lean -/

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_stationary_actual_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_stationary_actual_cap

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_stationary_actual_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_stationary_actual_cap

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryActualRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryActualRegularity

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryRegularAt_of_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryRegularAt_of_actual

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryRegularity

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryRegularAt_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedStationaryRegularAt_residual

/-! ## Aligned/Cross.lean -/

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_samePlanarEnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_samePlanarEnd

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_no_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_no_cross

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_cross_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_cross_actual

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_cross_levelRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_outgoing_cross_levelRegular

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_cross_actual_of_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_cross_actual_of_window

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_cross_levelRegular_of_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_cross_levelRegular_of_window

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_cross_levelRegular_of_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_incoming_cross_levelRegular_of_selection

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossRegularAt_of_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossRegularAt_of_actual

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossActualAt_of_jointWindows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossActualAt_of_jointWindows

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossRegularAt_of_jointWindows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossRegularAt_of_jointWindows

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossActualRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossActualRegularity

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retainedCrossRegularity

/-! ## Aligned/Main.lean -/

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_stationary_and_cross_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_stationary_and_cross_cap

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_allStripsRegular_of_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.retained_allStripsRegular_of_diagonal

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Aligned.exists_retained_regular_member_of_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Aligned.exists_retained_regular_member_of_diagonal

end JainFirst.Unconditional.CylindricalRegularity.Aligned.Audit
