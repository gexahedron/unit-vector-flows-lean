module

import JainFirst.Floer.LocallyFiniteCompatibleStructureBlend
import JainFirst.Floer.LocallyFiniteCompatibleStructureSmooth
import JainFirst.Floer.SpatialJetComposition
import JainFirst.Floer.SpatialJetOperations
import JainFirst.Floer.V4.StructureGaugeTransport
import JainFirst.Floer.V4.StructureGaugeJetTransport

/-! Axiom checks for compatible interpolation and all-order spatial jet transport. -/

/--
info: 'JainFirst.Floer.locallyFiniteCompatibleStructureBlend_eq_of_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteCompatibleStructureBlend_eq_of_support

/--
info: 'JainFirst.Floer.locallyFiniteCompatibleStructureBlend_endomorphism_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteCompatibleStructureBlend_endomorphism_eq_ref

/--
info: 'JainFirst.Floer.locallyFiniteCompatibleStructureBlend_toEndomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteCompatibleStructureBlend_toEndomorphism

/--
info: 'JainFirst.Floer.locallyFiniteCompatibleStructureBlend_contMDiffWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.locallyFiniteCompatibleStructureBlend_contMDiffWithinAt

/--
info: 'JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp

/--
info: 'JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed

/--
info: 'JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_prodMk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_prodMk

/--
info: 'JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_smul

/--
info: 'JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_finsetSum

/--
info: 'JainFirst.Floer.V4.polygonStructure_contDiffOn_inTangentCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.polygonStructure_contDiffOn_inTangentCoordinates

/--
info: 'JainFirst.Floer.V4.componentStructure_tendsto_of_compact_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.componentStructure_tendsto_of_compact_agreement

/--
info: 'JainFirst.Floer.V4.componentStructure_tendsto_of_canonical_jets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.componentStructure_tendsto_of_canonical_jets
