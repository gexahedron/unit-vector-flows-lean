module

public import JainFirst.NativeInterface.V2.AffineCornerNodeLimit
public import JainFirst.NativeInterface.V2.AffineTreePathGauge

/-!
# Exact affine corner node checks

These guards cover the actual mixed-corner dilation and fibre maps, both
retained-node limits, and descendant path evaluation at the surviving flags.
-/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.assembledWidth_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.assembledWidth_tendsto


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_width


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.edgeDilation_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.edgeDilation_tendsto


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_relative_dilation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_relative_dilation


/--
info: 'JainFirst.NativeInterface.V2.BoundaryAffine.between_forward_positive_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.BoundaryAffine.between_forward_positive_uniform


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_relativeGauge_fibre_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_relativeGauge_fibre_uniform


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_maps_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_maps_marks


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_inverse_maps_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_inverse_maps_surface


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_retainedNodeLimits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_retainedNodeLimits


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.DownPath.fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.DownPath.fork


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.DownPath.gauge_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.DownPath.gauge_coordinate


/--
info: 'JainFirst.NativeInterface.V2.DomainTree.DownPath.limitFlag_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.DownPath.limitFlag_puncture
