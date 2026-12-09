module

import JainFirst.Floer.RoundDiscProductTrineEquatorAcceptance

/-! Axiom audits for the exact class-restriction identity and the final
native fixed-class endpoint acceptance. -/

/-- info: 'JainFirst.NativeInterface.V2.discEndpointAcceptance_iff_classwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.discEndpointAcceptance_iff_classwise

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance_atReference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance_atReference

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance
