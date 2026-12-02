module

public import JainFirst.Pairwise.HamiltonianImageStripWeights

/-! Axiom audit for the actual endpoint isotopy and relative strip-weight transport. -/

/-- info: 'JainFirst.Floer.V4.chordTimeOneHomotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordTimeOneHomotopic

/-- info: 'JainFirst.Floer.V4.chordFinalFrameBranes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFinalFrameBranes

/--
info: 'JainFirst.Floer.V4.exists_chordFinalFrameStrip_endpoint_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.exists_chordFinalFrameStrip_endpoint_gauge
