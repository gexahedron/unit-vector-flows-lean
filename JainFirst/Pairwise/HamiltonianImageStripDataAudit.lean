module

public import JainFirst.Pairwise.HamiltonianImageStripData

/-! Axiom audit for the ordinary Floer data and actual chord identification. -/

/-- info: 'JainFirst.Floer.V4.chordFinalFrameFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFinalFrameFamily

/-- info: 'JainFirst.Floer.V4.chordFinalFrameData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFinalFrameData

/-- info: 'JainFirst.Floer.V4.chordFinalFrameChordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFinalFrameChordEquiv

/-- info: 'JainFirst.Floer.V4.chordFinalFrameChordEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFinalFrameChordEquiv_apply
