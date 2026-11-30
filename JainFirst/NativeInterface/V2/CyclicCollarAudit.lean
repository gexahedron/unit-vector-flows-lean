module

import JainFirst.NativeInterface.V2.CyclicCollarSmooth
import JainFirst.NativeInterface.V2.CyclicCollarEdges
import JainFirst.NativeInterface.V2.CommonOutputSewingSeparation
import JainFirst.NativeInterface.V2.OneNodeRawInheritedEnds

/-! Import-only axiom checks for the stable cyclic collars and extended endpoint geometry. -/

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_cyclicNeighbours_of_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_cyclicNeighbours_of_singleton

/-- info: 'JainFirst.NativeInterface.V2.cyclicCollarGauge_inv_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicCollarGauge_inv_marks

/-- info: 'JainFirst.NativeInterface.V2.cyclicCollarGauge_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicCollarGauge_coordinate

/-- info: 'JainFirst.NativeInterface.V2.cyclicCollarRegion_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicCollarRegion_separated

/-- info: 'JainFirst.NativeInterface.V2.cyclicEndChart_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicEndChart_separated

/-- info: 'JainFirst.NativeInterface.V2.cyclicEndChart_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicEndChart_tendsto

/-- info: 'JainFirst.NativeInterface.V2.cyclicEndChart_family_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicEndChart_family_smooth

/-- info: 'JainFirst.NativeInterface.V2.cyclicEndChart_marked_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicEndChart_marked_equivariant

/-- info: 'JainFirst.NativeInterface.V2.cyclicEndChart_boundarySides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicEndChart_boundarySides

/-- info: 'JainFirst.NativeInterface.V2.cyclicEndChart_fderiv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicEndChart_fderiv_ne_zero

/-- info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.firstSecondSewingChart_closureTargets_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.firstSecondSewingChart_closureTargets_disjoint

/-- info: 'JainFirst.NativeInterface.V2.oneNodeRawTransportedEndChart_atParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeRawTransportedEndChart_atParameter

/-- info: 'JainFirst.NativeInterface.V2.cyclicEndChart_coordinate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cyclicEndChart_coordinate_apply
