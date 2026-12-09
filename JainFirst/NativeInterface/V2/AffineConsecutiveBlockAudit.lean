module

import JainFirst.NativeInterface.V2.AffineNormalizedSubtreeGeometry
import JainFirst.NativeInterface.V2.AffineHarmonicExteriorMargin
import JainFirst.NativeInterface.V2.AffineHarmonicNormalizedCollars
import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterReadback
import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
import JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation

/-! Check the actual normalized frame and block model declarations. -/

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyGauge_inv_displacement_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBodyGauge_inv_displacement_norm

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineParentLabels_childInterval_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineParentLabels_childInterval_pair

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBody_subtreeSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineNormalizedBody_subtreeSpan

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineHarmonic_externalMark_ge_factor_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineHarmonic_externalMark_ge_factor_outer

/-- info: 'JainFirst.NativeInterface.V2.annularBlock_eq_of_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.annularBlock_eq_of_active

/-- info: 'JainFirst.NativeInterface.V2.blockMask_eq_zero_of_ne_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_eq_zero_of_ne_active

/-- info: 'JainFirst.NativeInterface.V2.blockMask_sum_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_sum_le_one

/-- info: 'JainFirst.NativeInterface.V2.ProjectiveBlock.exteriorRatio_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.ProjectiveBlock.exteriorRatio_real

/-- info: 'JainFirst.NativeInterface.V2.projectiveBlockMask_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockMask_real

/-- info: 'JainFirst.NativeInterface.V2.projectiveBlockMask_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockMask_contDiffAt

/-- info: 'JainFirst.NativeInterface.V2.eventually_projectiveNeighborFactor_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.eventually_projectiveNeighborFactor_eq_one

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_expandBlock_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_expandBlock_labels

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_expandBlock_leftNeighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_expandBlock_leftNeighbor

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_expandBlock_rightNeighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_expandBlock_rightNeighbor

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_unexpanded_splits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_unexpanded_splits

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineNormalizedHarmonicCollar_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineNormalizedHarmonicCollar_contains_iff

/-- info: 'JainFirst.NativeInterface.V2.NormalizedThinCollar.endpoints_eq_of_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.NormalizedThinCollar.endpoints_eq_of_contains

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_projectiveBlockMask_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_projectiveBlockMask_eq

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_projectiveBlockMask_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_projectiveBlockMask_guards

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_unexpandedMask_eventually_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_unexpandedMask_eventually_eq_zero
