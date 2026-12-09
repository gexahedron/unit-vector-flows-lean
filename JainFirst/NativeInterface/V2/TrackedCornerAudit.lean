module

public import JainFirst.NativeInterface.V2.TrackedCornerCharts

/-!
# Axiom checks for tracked plumbing corners

The checks cover the general ordered contraction and the exact conformal
corner trees of the one-node and two-edge charts.
-/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractEdgeSet_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractEdgeSet_ordered

/--
info: 'JainFirst.NativeInterface.V2.contractCorner_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contractCorner_matches

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.cornerFibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.cornerFibre

/--
info: 'JainFirst.NativeInterface.V2.cornerTreeMatches_singleEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cornerTreeMatches_singleEdge

/--
info: 'JainFirst.NativeInterface.V2.cornerTreeMatches_twoSews' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.cornerTreeMatches_twoSews

/--
info: 'JainFirst.NativeInterface.V2.trackedCornerLimit_of_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.trackedCornerLimit_of_matches

/--
info: 'JainFirst.NativeInterface.V2.TrackedTreePlumbingRealization.toTreePlumbingRealization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.TrackedTreePlumbingRealization.toTreePlumbingRealization

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewing_trackedCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewing_trackedCorner

/--
info: 'JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner_origin

/--
info: 'JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner_partial

/--
info: 'JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner_positive

/--
info: 'JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.TwoEdgeCorner.trackedCorner
