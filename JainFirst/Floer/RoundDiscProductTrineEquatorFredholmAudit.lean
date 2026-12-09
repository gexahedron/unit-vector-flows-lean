module

import JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import JainFirst.Floer.RoundDiscProductTrineEquatorTrace
import JainFirst.Floer.RoundDiscProductEquatorCartesian

/-! Axiom audit for the concrete product regularity and its physical frame. -/

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeDerivative_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeDerivative_regular

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeSlicedDerivative_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeSlicedDerivative_regular

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeResidual_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeResidual_derivative

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeMarkedRead_onto_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeMarkedRead_onto_kernel

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorFrameAt_boundary_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorFrameAt_boundary_range

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorPhysicalFibre_cartesian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorPhysicalFibre_cartesian
