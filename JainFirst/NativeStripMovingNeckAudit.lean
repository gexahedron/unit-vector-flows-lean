module

public import JainFirst.HamiltonianStripMovingNeck

/-! # Public checks for the actual bounded-energy strip estimates -/

/-- info: 'JainFirst.Floer.Strip.longitudinalShift_fderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.longitudinalShift_fderivWithin

/-- info: 'JainFirst.Floer.nativeStrip_movingNeck_sliceWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.nativeStrip_movingNeck_sliceWidth

/-- info: 'JainFirst.Floer.nativeStrip_movingNeck_gradientBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.nativeStrip_movingNeck_gradientBound

/-- info: 'JainFirst.Floer.V4.hamiltonianStrip_movingNeck_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hamiltonianStrip_movingNeck_controls
