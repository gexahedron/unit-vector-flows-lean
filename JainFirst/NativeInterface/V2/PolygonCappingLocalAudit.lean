module

import JainFirst.NativeInterface.V2.PolygonMarkedIndex
import JainFirst.CornerHolomorphicPower
import JainFirst.CornerRadialHardy
import JainFirst.DiscCornerPower
import JainFirst.DiscRealMultiplication
import JainFirst.CornerAngleGap
import JainFirst.CornerPowerJet
import JainFirst.WeightLpEquiv
import JainFirst.PuncturedDiscBounds
import JainFirst.NativeInterface.V2.AffineCappingNormGeometry
import JainFirst.DiscBoundaryPointIndex
import JainFirst.DiscSmoothApproximation

/-! Axiom checks for the local analytic ingredients of weighted polygon capping. -/

/-- info: 'JainFirst.NativeInterface.V2.polygonIndexRealization_of_fixed_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonIndexRealization_of_fixed_fredholm

/-- info: 'JainFirst.NativeInterface.V2.polygonIndex_mod_two_iff_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonIndex_mod_two_iff_fixed

/-- info: 'JainFirst.CornerCap.hasDerivAt_upperCornerPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.hasDerivAt_upperCornerPower

/-- info: 'JainFirst.CornerCap.contDiffAt_upperCornerPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.contDiffAt_upperCornerPower

/-- info: 'JainFirst.CornerCap.upperCornerPower_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.upperCornerPower_ofReal

/-- info: 'JainFirst.CornerCap.upperCornerPower_neg_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.upperCornerPower_neg_ofReal

/-- info: 'JainFirst.CornerCap.norm_fourCornerPower_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.norm_fourCornerPower_weighted

/-- info: 'JainFirst.CornerCap.eLpNorm_cornerRadial_div_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.eLpNorm_cornerRadial_div_le

/-- info: 'JainFirst.CornerCap.norm_discCornerPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.norm_discCornerPower

/-- info: 'JainFirst.CornerCap.hasDerivAt_discCornerPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.hasDerivAt_discCornerPower

/-- info: 'JainFirst.CornerCap.contDiffAt_discCornerPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.contDiffAt_discCornerPower

/-- info: 'JainFirst.DiscSobolev.representativeL_realMultiplicationW1pL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.representativeL_realMultiplicationW1pL

/-- info: 'JainFirst.DiscSobolev.valueL_realMultiplicationW1pL_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.valueL_realMultiplicationW1pL_ae

/-- info: 'JainFirst.CornerCap.fourCornerAngle_mem_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.fourCornerAngle_mem_gap

/-- info: 'JainFirst.CornerCap.exists_normalized_cornerAngle_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.exists_normalized_cornerAngle_homotopy

/-- info: 'JainFirst.CornerCap.weightedCylindricalJet_fourCornerPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.weightedCylindricalJet_fourCornerPower

/-- info: 'JainFirst.CornerCap.norm_fourCornerCRFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.norm_fourCornerCRFactor

/-- info: 'JainFirst.CornerCap.weightedCylindricalCR_fourCornerPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.weightedCylindricalCR_fourCornerPower

/-- info: 'JainFirst.weightLpEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.weightLpEquiv

/-- info: 'JainFirst.weightLpEquiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.weightLpEquiv_ae

/-- info: 'JainFirst.weightLpEquiv_symm_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.weightLpEquiv_symm_ae

/-- info: 'JainFirst.CornerCap.exists_reciprocal_bounds_of_finite_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.exists_reciprocal_bounds_of_finite_near

/-- info: 'JainFirst.CornerCap.markedDiscDistance_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.markedDiscDistance_eventually_eq

/-- info: 'JainFirst.CornerCap.inv_markedDiscDistance_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.CornerCap.inv_markedDiscDistance_le_sum

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.discCapVariable_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.discCapVariable_on_chart

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.exists_discCapVariable_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.exists_discCapVariable_factor

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.exists_cylindrical_end_simple_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.exists_cylindrical_end_simple_factors

/-- info: 'JainFirst.DiscSobolev.mem_ker_boundaryPointValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.mem_ker_boundaryPointValues

/-- info: 'JainFirst.DiscSobolev.boundaryPointValues_surjective_of_locally_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.boundaryPointValues_surjective_of_locally_constant

/-- info: 'JainFirst.DiscSobolev.boundaryDbarAddL_index_restrict_boundaryPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.boundaryDbarAddL_index_restrict_boundaryPoints

/-- info: 'JainFirst.DiscSobolev.dense_smoothRepresentedSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.dense_smoothRepresentedSubmodule

/-- info: 'JainFirst.DiscSobolev.mem_closure_smoothRepresentedSubmodule_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DiscSobolev.mem_closure_smoothRepresentedSubmodule_interior
