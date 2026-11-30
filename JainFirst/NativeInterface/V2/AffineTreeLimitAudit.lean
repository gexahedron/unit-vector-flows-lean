module

public import JainFirst.NativeInterface.V2.AffinePositiveConformalLimit
public import JainFirst.NativeInterface.V2.AffineEdgeRelative

/-!
# Axiom checks for affine tree limits

These guards cover the real marked splice limits, positive tree limits,
and the exact relative maps at vanishing original edges.
-/

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.finiteCoordinate_merged_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.finiteCoordinate_merged_first

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.inputGap_merged_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.inputGap_merged_parent

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.inputWidth_merged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.inputWidth_merged

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.range_coordinateSplice_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.range_coordinateSplice_zero

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.coordinateSplice_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.coordinateSplice_tendsto

/--
info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.mergedDomain_tendsto_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.mergedDomain_tendsto_positive

/--
info: 'JainFirst.NativeInterface.V2.BoundaryAffine.between_forward_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.BoundaryAffine.between_forward_tendstoUniformlyOn

/--
info: 'JainFirst.NativeInterface.V2.BoundaryAffine.between_inverse_tendstoUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.BoundaryAffine.between_inverse_tendstoUniformlyOn

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_positive_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_positive_family

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_positive_conformalLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_positive_conformalLimit

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_relative

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineContract_relative_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineContract_relative_collapse
