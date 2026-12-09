module

import JainFirst.Floer.RoundDiscProductTangentFrame
import JainFirst.Floer.RoundDiscProductEquatorFrame
import JainFirst.Floer.RoundDiscProductSlicedFredholm

/-! Axiom audit for the exact inverse frame and actual sliced operator. -/

/-- info: 'JainFirst.NativeInterface.V2.roundDiscProductTangentFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscProductTangentFrame_apply

/-- info: 'JainFirst.NativeInterface.V2.roundDiscEquatorFrameAt_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscEquatorFrameAt_derivative

/-- info: 'JainFirst.NativeInterface.V2.exists_roundDiscEquatorFrameAt_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_roundDiscEquatorFrameAt_bounds

/-- info: 'JainFirst.NativeInterface.V2.roundDiscProductSlicedDerivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscProductSlicedDerivative_eq

/-- info: 'JainFirst.NativeInterface.V2.roundDiscProductDerivative_sliced_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundDiscProductDerivative_sliced_regular
