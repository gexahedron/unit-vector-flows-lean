module

public import JainFirst.NativeInterface.V2.AffineAtlasCornerOverlap

/-!
# Verification of signed affine corner transitions

The guards cover exact branch order, the common span factor, numerical
regularity and the literal positive and corner overlap clauses.
-/

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.DownPath.coordinate_lt_of_firstSlot_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.DownPath.coordinate_lt_of_firstSlot_lt

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.external_input_between_descends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.external_input_between_descends

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.externalIntervalFrame_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.externalIntervalFrame_nonempty

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.recoveryExternalIndex_mem_widthInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.recoveryExternalIndex_mem_widthInterval

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.recoveryChildLast_mem_widthInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.recoveryChildLast_mem_widthInterval

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyParent_recover_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyParent_recover_width

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.ExternalIntervalFrame.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.ExternalIntervalFrame.width_pos

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.ExternalIntervalFrame.contDiffAt_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.ExternalIntervalFrame.contDiffAt_span

/--
info: 'JainFirst.NativeInterface.V2.DomainTree.ExternalIntervalFrame.parent_span_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.ExternalIntervalFrame.parent_span_eq

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.relativeWidth_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.relativeWidth_eq

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.relativeLocalCoordinate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.relativeLocalCoordinate_eq

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.relativeSewingScale_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.relativeSewingScale_eq

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.contDiffAt_relativeSewingScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.contDiffAt_relativeSewingScale

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.isOpen_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.isOpen_regular

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.contDiffOn_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.contDiffOn_transition

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.transition_positive_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.transition_positive_parent

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.regular_of_shared_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.regular_of_shared_limit

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.transition_eq_of_shared_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.transition_eq_of_shared_limit

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.overlapHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.overlapHomeomorph

/--
info: 'JainFirst.NativeInterface.V2.AffineChartPair.cornerOverlap_of_shared_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.AffineChartPair.cornerOverlap_of_shared_limit

/--
info: 'JainFirst.NativeInterface.V2.affineNormalizedBodyAtlas_cornerOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.affineNormalizedBodyAtlas_cornerOverlap

/--
info: 'JainFirst.NativeInterface.V2.affineNormalizedBodyAtlas_overlap_withCorners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.affineNormalizedBodyAtlas_overlap_withCorners

/--
info: 'JainFirst.NativeInterface.V2.affineNormalizedBodyCornerTransition_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.affineNormalizedBodyCornerTransition_eq
