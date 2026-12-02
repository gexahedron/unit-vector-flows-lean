module

import all JainFirst.Pairwise.HamiltonianImageGenerators
import all JainFirst.Pairwise.EndpointNullParameters
import all JainFirst.Pairwise.SimultaneousHamiltonianImage

/-! Axiom guards for the native moved-support generator correspondence and
the null exceptional set used for simultaneous endpoint transversality. -/

/-- info: 'JainFirst.Floer.V4.chordFinalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFinalHomeomorph

/-- info: 'JainFirst.Floer.V4.familyChordFinalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.familyChordFinalEquiv

/-- info: 'JainFirst.Floer.V4.finite_chords_of_finite_finalPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.finite_chords_of_finite_finalPoints

/-- info: 'JainFirst.Floer.V4.exists_null_bad_endpointParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.exists_null_bad_endpointParameters

/-- info: 'JainFirst.Floer.V4.exists_sphereHeight_simultaneous_nondegenerate_stripData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.exists_sphereHeight_simultaneous_nondegenerate_stripData

/-- info: 'JainFirst.Floer.V4.exists_sphereHeight_simultaneous_finite_chords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms JainFirst.Floer.V4.exists_sphereHeight_simultaneous_finite_chords
