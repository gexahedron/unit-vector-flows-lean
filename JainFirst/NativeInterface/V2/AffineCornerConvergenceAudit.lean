module

public import JainFirst.NativeInterface.V2.AffineBodyCornerCenter
public import JainFirst.NativeInterface.V2.AffineCornerNodeAudit
public import JainFirst.NativeInterface.V2.AffineTreeLimitAudit

/-!
# Affine corner convergence checks

The guards cover the actual fixed-body conformal limit, the exact retained
flags and side labels, and the moving-body comparisons at the centre slice.
-/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineParentExternalIndex_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineParentExternalIndex_puncture


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineParentExternalIndex_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineParentExternalIndex_labels


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineParentExternalIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineParentExternalIndex_eq


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.edgeCoordinate_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.edgeCoordinate_bounds


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.DownPath.coordinate_mem_subtreeInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.DownPath.coordinate_mem_subtreeInterval


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.leftmostExternal_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.leftmostExternal_label


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_leftmostExternal_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_leftmostExternal_point


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.rightmostExternal_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.rightmostExternal_label


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_rightmostExternal_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_rightmostExternal_point


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineCornerGauge_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCornerGauge_real


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineCornerPulledCoordinate_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCornerPulledCoordinate_puncture


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineCornerGauge_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCornerGauge_output


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineCorner_puncture_has_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCorner_puncture_has_limit


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineCorner_markedClusters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCorner_markedClusters


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineCorner_finiteCluster_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineCorner_finiteCluster_bounds


/--
info: 'JainFirst.NativeInterface.V2.outputFrame_side_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.outputFrame_side_eq_image


/--
info: 'JainFirst.NativeInterface.V2.labelledSides_of_affine_clusterExtrema' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.labelledSides_of_affine_clusterExtrema


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_corner_conformalLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_corner_conformalLimit


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_trackedCornerLimit_of_parent_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_trackedCornerLimit_of_parent_eq


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.bodyTree_affineParentLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.bodyTree_affineParentLabels


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyContraction_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyContraction_center


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.AffineBodyTrackedCornerLimit.toTrackedCornerLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.AffineBodyTrackedCornerLimit.toTrackedCornerLimit


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBody_center_corner_conformalLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBody_center_corner_conformalLimit


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineBodyTrackedCornerLimit_of_bodyCount_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineBodyTrackedCornerLimit_of_bodyCount_zero
