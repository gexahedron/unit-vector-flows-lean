module

import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSection
import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseDerivative

/-! Guard the verified indexed section and literal extended-chart derivatives. -/

/-- info: 'JainFirst.NativeInterface.V2.hasFDerivAt_roundTorusMovingHemisphereDiscIndexedSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.hasFDerivAt_roundTorusMovingHemisphereDiscIndexedSection

/-- info: 'JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedSection_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedSection_eq_zero

/-- info: 'JainFirst.NativeInterface.V2.contMDiff_roundTorusMovingHemisphereDiscMarkedPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contMDiff_roundTorusMovingHemisphereDiscMarkedPhase

/-- info: 'JainFirst.NativeInterface.V2.exists_roundTorusMovingHemisphereDiscMarkedPhase_extChart_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_roundTorusMovingHemisphereDiscMarkedPhase_extChart_derivative
