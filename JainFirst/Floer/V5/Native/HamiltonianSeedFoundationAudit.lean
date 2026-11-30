module

import JainFirst.Floer.V5.Native.CountableHamiltonianSeedParameters
import JainFirst.Floer.V5.Native.CompactHamiltonianSeedFamilies
import JainFirst.Floer.V5.Native.DenseCompactHamiltonianSeeds
import JainFirst.Floer.CompactlySupportedPolygonSeeds
import JainFirst.Floer.CompactifiedHamiltonianSeeds
import JainFirst.Floer.V5.Native.CompactHamiltonianSeedDerivatives
import JainFirst.Floer.V5.Native.CompactSupportedLpAction
import JainFirst.Floer.ConsecutiveBlockSeedCompactSupport
import JainFirst.Floer.PolygonBlockSeedActions

/-! Kernel audit of the compactified seeds, summable Banach parameters, and weighted coefficient bounds. -/

/-- info: 'JainFirst.Floer.V5.Native.hamiltonianSeedParameters_secondCountable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.hamiltonianSeedParameters_secondCountable

/-- info: 'JainFirst.Floer.V5.Native.exists_countableHamiltonianSeedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_countableHamiltonianSeedFamily

/-- info: 'JainFirst.Floer.V5.Native.exists_compactHamiltonianSeedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_compactHamiltonianSeedFamily

/-- info: 'JainFirst.Floer.V5.Native.exists_denseCompactHamiltonianSeedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_denseCompactHamiltonianSeedFamily

/-- info: 'JainFirst.Floer.V5.Native.mem_closure_range_of_hamiltonianSeed_singletons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.mem_closure_range_of_hamiltonianSeed_singletons

/-- info: 'JainFirst.NativeInterface.V2.contMDiff_complex_covector_of_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contMDiff_complex_covector_of_apply

/-- info: 'JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_compactlySupported_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_compactlySupported_covector

/-- info: 'JainFirst.NativeInterface.V2.compactifyComplexSeed_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.compactifyComplexSeed_contMDiff

/-- info: 'JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_compactified_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_compactified_covector

/-- info: 'JainFirst.Floer.V5.Native.exists_pullback_fderiv_bound_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_pullback_fderiv_bound_on_compact

/-- info: 'JainFirst.Floer.V5.Native.exists_compactSupportedLpAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_compactSupportedLpAction

/-- info: 'JainFirst.NativeInterface.V2.blockSeedHamiltonian_eq_zero_off_bodyCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockSeedHamiltonian_eq_zero_off_bodyCompactSupport

/-- info: 'JainFirst.NativeInterface.V2.polygonMeasure_lt_top_bodyCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonMeasure_lt_top_bodyCompactSupport

/-- info: 'JainFirst.NativeInterface.V2.polygonBlockSeedAction_zero_off_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonBlockSeedAction_zero_off_compact

/-- info: 'JainFirst.NativeInterface.V2.exists_polygonBlockSeedAction_eq_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_polygonBlockSeedAction_eq_intrinsic
