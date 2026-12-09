module

public import JainFirst.NativeInterface.V2.EdgeContraction

/-!
# Axiom checks for one-edge contraction

These checks cover the combinatorial contraction with a supplied merged domain.
-/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.retainedEdgesAtSingleSmoothing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.retainedEdgesAtSingleSmoothing

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractVertex_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractVertex_eq_iff

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractInputEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractInputEquiv

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractEdge_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractEdge_valid

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractExternalInput_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractExternalInput_labels

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractEdge_parent_arity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractEdge_parent_arity

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractEdge_edges_eq_zero_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractEdge_edges_eq_zero_card

/--
info: 'JainFirst.NativeInterface.V2.EdgeContraction.spliceLabels_twoTriangles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.EdgeContraction.spliceLabels_twoTriangles
