module

import JainFirst.Floer.RoundDiscProductTrineEquatorSection
import JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame

/-! Axiom audit for the actual physical trine–equator section and inverse frame. -/

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorNativeMap_real_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorNativeMap_real_boundary

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorNativeFrame_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorNativeFrame_boundary

/-- info: 'JainFirst.NativeInterface.V2.exists_roundDiscEquatorNativeFrame_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_roundDiscEquatorNativeFrame_bounds

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorNativeResidual_ae_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorNativeResidual_ae_physical

/-- info: 'JainFirst.NativeInterface.V2.roundDiscProductPhysicalVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscProductPhysicalVariation

/-- info: 'JainFirst.NativeInterface.V2.exists_roundTrineEquatorPhysicalSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_roundTrineEquatorPhysicalSection
