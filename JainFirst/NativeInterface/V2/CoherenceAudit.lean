module

public import JainFirst.Floer.V4.SeidelObstruction
public import JainFirst.NativeInterface.V2.PlumbingObstruction
public import JainFirst.NativeInterface.V2.TrianglePlumbing
public import JainFirst.NativeInterface.V2.TriangleRecovery

/-!
# Coherence repairs: positive base chart and rejected former specifications

These results construct one triangle chart and refute two frozen old predicates.
They do not establish existence of the repaired coherent perturbation data.
-/

#check JainFirst.NativeInterface.V2.triangleSewingPatch_coordinates
#check JainFirst.NativeInterface.V2.not_exactPlumbingCoordinateRealization
#check JainFirst.Floer.V4.not_exactSeidelConsistency

/--
info: 'JainFirst.NativeInterface.V2.eq_normalizedTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.eq_normalizedTriangle

/--
info: 'JainFirst.NativeInterface.V2.triangleSewingPatch_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.triangleSewingPatch_coordinates

/--
info: 'JainFirst.NativeInterface.V2.not_exactPlumbingCoordinateRealization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.not_exactPlumbingCoordinateRealization

/--
info: 'JainFirst.Floer.V4.not_exactSeidelConsistency' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.not_exactSeidelConsistency

#check JainFirst.NativeInterface.V2.triangleNormalizer_puncture

/--
info: 'JainFirst.NativeInterface.V2.triangleNormalizer_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.triangleNormalizer_puncture

#check JainFirst.NativeInterface.V2.triangle_componentLimit_cluster_eq_id

/--
info: 'JainFirst.NativeInterface.V2.triangle_componentLimit_cluster_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.triangle_componentLimit_cluster_eq_id

#check JainFirst.NativeInterface.V2.triangleComponentSewingPatch_coordinates

/--
info: 'JainFirst.NativeInterface.V2.triangleComponentSewingPatch_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.triangleComponentSewingPatch_coordinates

#check JainFirst.NativeInterface.V2.triangleComponentSewingPatch_recovers

/--
info: 'JainFirst.NativeInterface.V2.triangleComponentSewingPatch_recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.triangleComponentSewingPatch_recovers
