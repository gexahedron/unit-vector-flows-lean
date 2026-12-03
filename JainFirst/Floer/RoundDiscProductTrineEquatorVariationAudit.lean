module

import JainFirst.Floer.RoundDiscProductTrineEquatorVariation

/-! Axiom audits for the genuine product state-line change of coordinates
and its exact native trine–equator specialization. -/

/-- info: 'JainFirst.NativeInterface.V2.roundDiscProductStateVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscProductStateVariation

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeVariation
