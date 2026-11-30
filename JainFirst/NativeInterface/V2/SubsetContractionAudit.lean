module

public import JainFirst.NativeInterface.V2.SubsetContraction

/-!
# Axiom checks for arbitrary edge-set contraction

These checks cover the finite tree contraction and its corner coordinates.
-/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.compose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.compose

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.externalInput_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.externalInput_labels

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.fibreInput_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.fibreInput_labels

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.fibreExternalInput_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.fibreExternalInput_labels

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.arity_eq_fibreInput_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.arity_eq_fibreInput_card

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.withMergedDomains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.EdgeSetContraction.withMergedDomains

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractEdgeSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractEdgeSet

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractCorner_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractCorner_edges

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.contractCorner_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.contractCorner_fibre
