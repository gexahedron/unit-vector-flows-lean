module

import JainFirst.Floer.V4.BodyStructureComponentLimits
import JainFirst.Floer.ConsecutiveBlockBodyFloerGeometry
import JainFirst.Floer.ConsecutiveBlockBodyFloerCore
import JainFirst.Floer.ConsecutiveBlockBodyCoherence
import JainFirst.Floer.ConsecutiveBlockBodyCompactSupport
import JainFirst.Floer.PolygonHamiltonianDirection
import JainFirst.Floer.ConsecutiveBlockSeedCovectors
import JainFirst.Floer.ConsecutiveBlockSeedDirections
import JainFirst.Floer.ConsecutiveBlockSeedWeightedWindow
import JainFirst.Floer.V5.Native.IntrinsicPolygonHamiltonianDetection
import JainFirst.Floer.V5.Native.IntrinsicPolygonUniversal
import JainFirst.Floer.V5.Native.IntrinsicPolygonWeightedUniversal

/-! Kernel audit of the literal body coherence and native weighted Hamiltonian detector. -/

/-- info: 'JainFirst.Floer.V4.componentStructure_tendsto_of_body_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.componentStructure_tendsto_of_body_selection

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_smoothDomainDependence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_smoothDomainDependence

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_structurePlateaus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_structurePlateaus

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_matchesEnds

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_positiveAutEquivariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_positiveAutEquivariance

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_boundaryStructures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_boundaryStructures

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_seidelConsistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_seidelConsistency

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_harmonicThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_harmonicThin

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_harmonicAtlas_sewingCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_harmonicAtlas_sewingCompatible

/-- info: 'JainFirst.NativeInterface.V2.blockBodyFloerGeometry_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyFloerGeometry_coherent

/-- info: 'JainFirst.NativeInterface.V2.isCompact_blockBodyCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.isCompact_blockBodyCompactSupport

/-- info: 'JainFirst.NativeInterface.V2.blockBodyCompactSupport_subset_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyCompactSupport_subset_openDisc

/-- info: 'JainFirst.NativeInterface.V2.blockBodyStructure_eq_base_off_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockBodyStructure_eq_base_off_compact

/-- info: 'JainFirst.Floer.sourceTransverseCovector_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.sourceTransverseCovector_transverse

/-- info: 'JainFirst.Floer.PolygonData.residualAlong_eq_sub_of_transverseHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonData.residualAlong_eq_sub_of_transverseHamiltonian

/-- info: 'JainFirst.Floer.PolygonData.hasDerivAt_residualAlong_of_transverseHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PolygonData.hasDerivAt_residualAlong_of_transverseHamiltonian

/-- info: 'JainFirst.NativeInterface.V2.isOpen_blockSeedFreeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.isOpen_blockSeedFreeRegion

/-- info: 'JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_covector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_covector

/-- info: 'JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_transverse

/-- info: 'JainFirst.NativeInterface.V2.polygonMeasure_blockSeedFreeRegion_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonMeasure_blockSeedFreeRegion_lt_top

/-- info: 'JainFirst.NativeInterface.V2.polygonMeasure_pos_on_blockSeedFreeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonMeasure_pos_on_blockSeedFreeRegion

/-- info: 'JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_weightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_blockSeedHamiltonian_eq_weightedSlots

/-- info: 'JainFirst.Floer.V5.Native.exists_intrinsicPolygonHamiltonian_integral_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_intrinsicPolygonHamiltonian_integral_pos

/-- info: 'JainFirst.Floer.V5.Native.surjective_polygonUniversal_of_intrinsicInteriorHamiltonians' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.surjective_polygonUniversal_of_intrinsicInteriorHamiltonians

/-- info: 'JainFirst.Floer.V5.Native.surjective_weightedPolygonUniversal_of_intrinsicInteriorHamiltonians' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.surjective_weightedPolygonUniversal_of_intrinsicInteriorHamiltonians
