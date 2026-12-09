module

public import JainFirst.NativeInterface.V2.StableNormalizationSmooth
public import JainFirst.NativeInterface.V2.NormalizedDomainChart
public import JainFirst.NativeInterface.V2.ComponentClusterOrder
public import JainFirst.NativeInterface.V2.ComponentAngleConvergence
public import JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
public import JainFirst.NativeInterface.V2.NormalizedRepresentativeGeometry
public import JainFirst.NativeInterface.V2.ComponentLabels

/-!
# Axiom checks for stable interior domain coordinates

These declarations construct and normalize the marked domains. They do not
establish nodal chart coverage or existence of coherent perturbation data.
-/

/--
info: 'JainFirst.NativeInterface.V2.boundaryCayleyAngle_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.boundaryCayleyAngle_coordinate

/--
info: 'JainFirst.NativeInterface.V2.stableNormalizedDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stableNormalizedDomain

/--
info: 'JainFirst.NativeInterface.V2.stableNormalizer_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stableNormalizer_puncture

/--
info: 'JainFirst.NativeInterface.V2.stableNormalizer_inv_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stableNormalizer_inv_puncture

/--
info: 'JainFirst.NativeInterface.V2.triangleGaugeFormula_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.triangleGaugeFormula_eq

/--
info: 'JainFirst.NativeInterface.V2.contDiffAt_triangleGaugeFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiffAt_triangleGaugeFormula

/--
info: 'JainFirst.NativeInterface.V2.triangleGauge_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.triangleGauge_contDiffOn

/--
info: 'JainFirst.NativeInterface.V2.stableNormalizer_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stableNormalizer_contDiffOn

/--
info: 'JainFirst.NativeInterface.V2.normalizedDomainHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedDomainHomeomorph

/--
info: 'JainFirst.NativeInterface.V2.contDiff_normalizedDomain_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiff_normalizedDomain_angle

/--
info: 'JainFirst.NativeInterface.V2.normalizedInteriorSewingPatch_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedInteriorSewingPatch_coordinates

/--
info: 'JainFirst.NativeInterface.V2.contDiff_boundaryCayleyAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiff_boundaryCayleyAngle

/--
info: 'JainFirst.NativeInterface.V2.stableNormalizedDomain_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stableNormalizedDomain_contDiffOn

/--
info: 'JainFirst.NativeInterface.V2.componentLimit_cluster_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_cluster_cyclic

/--
info: 'JainFirst.NativeInterface.V2.componentLimit_same_arity_cluster_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_same_arity_cluster_eq_id

/--
info: 'JainFirst.NativeInterface.V2.normalizedParents_tendsto_of_componentLimit_same_arity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedParents_tendsto_of_componentLimit_same_arity

/--
info: 'JainFirst.NativeInterface.V2.normalizedDomain_tendsto_of_componentLimit_same_arity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedDomain_tendsto_of_componentLimit_same_arity

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_embed_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_embed_puncture

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_embed_image_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_embed_image_side

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_surfaceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_surfaceHomeomorph

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_coordinates

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_recovers

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_componentAngle_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_componentAngle_contDiff

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_embed_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_embed_contDiffOn

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_has_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_has_center

/--
info: 'JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.normalizedRepresentativeSewingPatch_geometry

/--
info: 'JainFirst.NativeInterface.V2.stableNormalizer_image_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.stableNormalizer_image_side

/--
info: 'JainFirst.NativeInterface.V2.componentLimit_same_arity_labels_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_same_arity_labels_eq
