module

public import JainFirst.Unconditional.Gluing.NativeConvergenceTail
public import JainFirst.Unconditional.Gluing.ParametricNewton

/-!
# Axiom audit for Gate 4 packages G4-A, G4-B, G4-C, G4-D and G4-N

The collar assembly (`FaceCollars.exists_compactification`), one-dimensional invariance of
domain and the collar of a continuous injective gluing family are unconditional topology.
The adapters to `NativeCompactificationAcceptance` and `GraphNativeCompactifications` are
conditional on `CollarRoute` (open Gate 3 and Gate 4 work).
-/

/--
info: 'JainFirst.Unconditional.Gluing.FaceCollars.exists_compactification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.FaceCollars.exists_compactification

/--
info: 'JainFirst.Unconditional.Gluing.exists_isOpenEmbedding_real_of_locallyReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.exists_isOpenEmbedding_real_of_locallyReal

/--
info: 'JainFirst.Unconditional.Gluing.isOpen_image_of_locallyReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.isOpen_image_of_locallyReal

/--
info: 'JainFirst.Unconditional.Gluing.FaceCollars.eventually_tail_ofGluing_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.FaceCollars.eventually_tail_ofGluing_iff

/--
info: 'JainFirst.Unconditional.Gluing.seqCompact_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.seqCompact_of_extraction

/--
info: 'JainFirst.Unconditional.Gluing.gate4Accepted_of_collars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.gate4Accepted_of_collars

/--
info: 'JainFirst.Unconditional.Gluing.collarsAt_of_gluingAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.collarsAt_of_gluingAt

/--
info: 'JainFirst.Unconditional.Gluing.graphNativeCompactifications_of_collarRoutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.graphNativeCompactifications_of_collarRoutes

/--
info: 'JainFirst.Unconditional.Gluing.fullConverges_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.fullConverges_congr

/--
info: 'JainFirst.Unconditional.Gluing.nativeConv_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.nativeConv_congr

/--
info: 'JainFirst.Unconditional.Gluing.gluingAt_of_convergence_and_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.gluingAt_of_convergence_and_coverage

/--
info: 'JainFirst.Unconditional.Gluing.exists_continuous_sliceZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.exists_continuous_sliceZero

/--
info: 'JainFirst.Unconditional.Gluing.neumannRightInverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.neumannRightInverse_spec

/--
info: 'JainFirst.Unconditional.Gluing.continuousAt_neumannRightInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.continuousAt_neumannRightInverse

/--
info: 'JainFirst.Unconditional.Gluing.gluingAtFace_of_convergence_and_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.gluingAtFace_of_convergence_and_coverage

/--
info: 'JainFirst.Unconditional.Gluing.gluingAt_of_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.gluingAt_of_faces
