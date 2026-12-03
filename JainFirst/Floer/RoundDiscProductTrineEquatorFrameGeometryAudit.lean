module

import JainFirst.Floer.RoundDiscProductTrineEquatorFrameGeometry
import JainFirst.Floer.RoundDiscProductTrineEquatorOrbit

/-! Axiom audit for exact embedded boundary tangents, bounded original
product frame and the two genuine normalized source directions. -/

/-- info: 'JainFirst.NativeInterface.V2.exists_roundTrineEquatorNativeFrame_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_roundTrineEquatorNativeFrame_bounds

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeFrame_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeFrame_boundary

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeSlice_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeSlice_orbit

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeDerivative_orbit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeDerivative_orbit_zero
