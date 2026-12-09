module

public import JainFirst.NativeInterface.V2.NestedChainCorners

/-!
# Axiom checks for the nested chain

These guards cover the actual affine gauges and all four strata of the chain.
-/

/--
info: 'JainFirst.NativeInterface.V2.RealBoundaryMarks.componentLimit_of_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.RealBoundaryMarks.componentLimit_of_affine

/--
info: 'JainFirst.NativeInterface.V2.BoundaryAffine.gauge_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.BoundaryAffine.gauge_trans

/--
info: 'JainFirst.NativeInterface.V2.NestedChainPlumbing.parentDomain_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.NestedChainPlumbing.parentDomain_normalized

/--
info: 'JainFirst.NativeInterface.V2.NestedChainPlumbing.parentDomain_tendsto_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.NestedChainPlumbing.parentDomain_tendsto_positive

/--
info: 'JainFirst.NativeInterface.V2.NestedChainPlumbing.treeConformalLimit_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.NestedChainPlumbing.treeConformalLimit_origin

/--
info: 'JainFirst.NativeInterface.V2.NestedChainPlumbing.treeConformalLimit_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.NestedChainPlumbing.treeConformalLimit_partial

/--
info: 'JainFirst.NativeInterface.V2.NestedChainPlumbing.treeConformalLimit_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.NestedChainPlumbing.treeConformalLimit_positive

/--
info: 'JainFirst.NativeInterface.V2.NestedChainPlumbing.trackedCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.NestedChainPlumbing.trackedCorner
