module

public import JainFirst.NativeInterface.V2.AffineTreeContraction
public import JainFirst.NativeInterface.V2.CommonOutputSewingSurface

/-!
# Axiom checks for geometric tree contraction

The guards check the marked splice, its common child-output coordinate,
and the finite composition of actual merging domains and gauges.
-/

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.mergedDomain_parent_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.mergedDomain_parent_input

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.mergedDomain_child_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.mergedDomain_child_input

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.childGauge_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.childGauge_output

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputRootGauge_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputRootGauge_node

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputChildGauge_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputChildGauge_input

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInput_plumbing_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInput_plumbing_relation

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputDilation_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputDilation_le_two_mul

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputRootGauge_inv_mapsTo_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputRootGauge_inv_mapsTo_surface

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputChildGauge_inv_mapsTo_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputChildGauge_inv_mapsTo_surface

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.singleAffineContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.singleAffineContraction

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.AffineContraction.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.AffineContraction.trans

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_matches
