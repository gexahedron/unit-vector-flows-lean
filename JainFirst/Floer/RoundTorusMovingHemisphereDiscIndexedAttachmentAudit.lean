module

import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedVariation
import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSectionPhysical
import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedOrbit

/-! Guard the literal indexed physical CR section and its actual variation in the same frame. -/

/-- info: 'JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedVariation

/-- info: 'JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedSection_ae_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedSection_ae_physical

/-- info: 'JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedOrbit_raw_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTorusMovingHemisphereDiscIndexedOrbit_raw_physical
