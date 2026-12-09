module

import JainFirst.Floer.ConsecutiveBlockBodySupport
import JainFirst.Floer.ConsecutiveBlockBodyProjective
import JainFirst.Floer.ConsecutiveBlockBodySeparation
import JainFirst.Floer.ConsecutiveBlockBodyStructures
import JainFirst.Floer.CompatibleBodyProfile
import JainFirst.Floer.SignedProjectiveBodyStructures
import JainFirst.Floer.SignedProjectiveBodyComponents
import JainFirst.Floer.SignedProjectiveBodyReadback
import JainFirst.Floer.ConsecutiveBlockBodyStructureFamilies
import JainFirst.Floer.AffineHarmonicBodyStructureGerms

/-! Axiom audit for the actual compatible body-profile infrastructure. -/

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_unexpandedBodyWeight_eventually_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_unexpandedBodyWeight_eventually_eq_zero

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_expandedSingletonBodyWeight_eventually_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_expandedSingletonBodyWeight_eventually_eq_zero

/-- info: 'JainFirst.NativeInterface.V2.projectiveBlockCoreCoordinate_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockCoreCoordinate_contDiffAt

/-- info: 'JainFirst.NativeInterface.V2.projectiveBlockBodyWeight_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockBodyWeight_real

/-- info: 'JainFirst.NativeInterface.V2.projectiveBlockBodyWeight_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockBodyWeight_contDiffAt

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_projectiveBlockCoreCoordinate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_projectiveBlockCoreCoordinate_eq

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_projectiveBlockBodyWeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_projectiveBlockBodyWeight_eq

/-- info: 'JainFirst.NativeInterface.V2.componentLimit_projectiveBlockBody_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.componentLimit_projectiveBlockBody_guards

/-- info: 'JainFirst.NativeInterface.V2.blockBodyWeight_eq_zero_of_ne_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyWeight_eq_zero_of_ne_active

/-- info: 'JainFirst.NativeInterface.V2.blockMask_eq_zero_of_body_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockMask_eq_zero_of_body_active

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_cayley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_cayley

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_eq_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_eq_base

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_eq_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_eq_neck

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_eq_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_eq_seed

/-- info: 'JainFirst.Floer.supportedCayleyStructure_cayley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.supportedCayleyStructure_cayley

/-- info: 'JainFirst.Floer.supportedCayleyStructure_at_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.supportedCayleyStructure_at_eq_ref

/-- info: 'JainFirst.Floer.bodyCayleyParameter_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.bodyCayleyParameter_hasDerivAt_zero

/-- info: 'JainFirst.NativeInterface.V2.signedBodyStructure_exists_open_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedBodyStructure_exists_open_smooth

/-- info: 'JainFirst.NativeInterface.V2.signedBodyStructure_eq_of_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedBodyStructure_eq_of_readback

/-- info: 'JainFirst.NativeInterface.V2.signedBodyStructure_componentGuards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedBodyStructure_componentGuards

/-- info: 'JainFirst.NativeInterface.V2.signedBodyStructure_eq_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedBodyStructure_eq_component

/-- info: 'JainFirst.NativeInterface.V2.signedBodyStructure_eq_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.signedBodyStructure_eq_positive

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_family_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_family_smooth

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_boundary

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_stableNormalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_stableNormalizer

/-- info: 'JainFirst.NativeInterface.V2.DomainTree.affineHarmonicBodyStructure_signed_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.DomainTree.affineHarmonicBodyStructure_signed_germ
