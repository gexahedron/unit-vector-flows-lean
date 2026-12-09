module

public import JainFirst.NativeInterface.V2.AffineCenteredCornerOverlap
import all JainFirst.NativeInterface.V2.AffineReparametrizedLimitGraph
import all JainFirst.NativeInterface.V2.AffineReparametrizedAtlasOverlap

/-!
# Verification of compressed affine corner transitions

The guards cover the signed conjugation on open chart images, its
identity with the raw positive graph, and the two literal overlap clauses
for the actual centered patch atlas.
-/

/--
info: 'JainFirst.NativeInterface.V2.SignedSewingReparametrization.left_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SignedSewingReparametrization.left_inv

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.reparamOverlap_relOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.reparamOverlap_relOpen

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.contDiffOn_reparamTransition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.contDiffOn_reparamTransition

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.reparamOverlapHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.reparamOverlapHomeomorph

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.reparamTransition_positive_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.reparamTransition_positive_parent

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.reparamCornerOverlap_of_shared_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.reparamCornerOverlap_of_shared_limit

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.reparamOverlap_approached_by_positive_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.reparamOverlap_approached_by_positive_pairs

/--
info: '_private.JainFirst.NativeInterface.V2.AffineReparametrizedLimitGraph.0.JainFirst.NativeInterface.V2.AffineChartPair.reparam_extTransition_eq_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.reparam_extTransition_eq_conjugate

/--
info: '_private.JainFirst.NativeInterface.V2.AffineReparametrizedAtlasOverlap.0.JainFirst.NativeInterface.V2.AffineReparametrizedPatchFamily.limitTransition_eq_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineReparametrizedPatchFamily.limitTransition_eq_conjugate

/--
info: 'JainFirst.NativeInterface.V2.AffineReparametrizedPatchFamily.cornerOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineReparametrizedPatchFamily.cornerOverlap

/--
info: 'JainFirst.NativeInterface.V2.AffineReparametrizedPatchFamily.positiveOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineReparametrizedPatchFamily.positiveOverlap

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodySignedReparametrizationWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodySignedReparametrizationWith

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodySignedReparametrizationWith_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodySignedReparametrizationWith_apply

/--
info: 'JainFirst.NativeInterface.V2.affineNormalizedCenteredCornerTransition_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.affineNormalizedCenteredCornerTransition_eq

/--
info: 'JainFirst.NativeInterface.V2.affineNormalizedCenteredAtlas_cornerOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.affineNormalizedCenteredAtlas_cornerOverlap

/--
info: 'JainFirst.NativeInterface.V2.affineNormalizedCenteredAtlas_overlap_withCorners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.affineNormalizedCenteredAtlas_overlap_withCorners
