module

import JainFirst.Floer.RoundDiscProductTrineEquatorPhysicalOrbit
import JainFirst.Floer.RoundDiscProductEquatorVariation

/-! Axiom audit for the literal product conformal orbit jets and the actual
constant sphere native state derivative. -/

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeOrbit_raw_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeOrbit_raw_physical

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorPhysicalFibre_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorPhysicalFibre_variation

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorNativeVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorNativeVariation
