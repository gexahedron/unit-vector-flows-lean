module

import JainFirst.Floer.V5.Native.CompactHamiltonianLpAction
import JainFirst.Floer.PolygonBlockSeedSourceFeatures
import JainFirst.Floer.V4.SphereProductCotangentFrames
import JainFirst.Floer.V5.Native.PolygonHamiltonianSeedParameters
import JainFirst.Floer.V5.Native.PolygonSeedSelectedSingleton
import JainFirst.Floer.V5.Native.PolygonBlockSeedResidualSlope
import JainFirst.Floer.V5.Native.PolygonSelectedParameterRange
import JainFirst.Floer.V4.SphereProductPolygonSeedPullback
import JainFirst.Floer.V5.Native.SphereProductPolygonParameterRange
import JainFirst.Floer.V5.Native.SphereProductPolygonUniversal
import JainFirst.Floer.V5.Native.CoherentPolygonHamiltonianSeedParameters

/-! Kernel audit of the selected coherent Banach parameter, exact native slopes, and original weighted sphere-product universal operator. -/

/-- info: 'JainFirst.Floer.V5.Native.exists_compactHamiltonianLpAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_compactHamiltonianLpAction

/-- info: 'JainFirst.NativeInterface.V2.polygonBlockSeedDirection_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonBlockSeedDirection_continuousOn

/-- info: 'JainFirst.NativeInterface.V2.blockSeedHamiltonian_eq_sourceFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockSeedHamiltonian_eq_sourceFeatures

/-- info: 'JainFirst.Floer.V4.continuous_sphereProduct_pullbackCotangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuous_sphereProduct_pullbackCotangent

/-- info: 'JainFirst.Floer.V4.continuousOn_sphereProduct_of_ambientFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuousOn_sphereProduct_of_ambientFrame

/-- info: 'JainFirst.Floer.V5.Native.exists_polygonHamiltonianSeedParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_polygonHamiltonianSeedParameters

/-- info: 'JainFirst.Floer.V5.Native.blockSeedFamilyParameterCLM_apply_selectedSingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.blockSeedFamilyParameterCLM_apply_selectedSingleton

/-- info: 'JainFirst.Floer.V5.Native.blockSeedParameterGeometry_form_eq_add_selectedSingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.blockSeedParameterGeometry_form_eq_add_selectedSingleton

/-- info: 'JainFirst.Floer.V5.Native.polygonBlockSeedResidual_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.polygonBlockSeedResidual_affine

/-- info: 'JainFirst.Floer.V5.Native.polygonBlockSeedParameterSingleton_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.polygonBlockSeedParameterSingleton_ae

/-- info: 'JainFirst.Floer.V5.Native.polygonBlockSeedAction_mem_selectedParameterClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.polygonBlockSeedAction_mem_selectedParameterClosure

/-- info: 'JainFirst.Floer.V5.Native.surjective_weightedPolygonUniversal_of_selectedParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.surjective_weightedPolygonUniversal_of_selectedParameters

/-- info: 'JainFirst.Floer.V4.sphereProductSeedFeature_contMDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereProductSeedFeature_contMDiffOn

/-- info: 'JainFirst.Floer.V4.sphereProductSeedLinearCoefficient_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.sphereProductSeedLinearCoefficient_continuousOn

/-- info: 'JainFirst.Floer.V4.polygonBlockSeedAction_eq_sphereProductSeedCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.polygonBlockSeedAction_eq_sphereProductSeedCoefficient

/-- info: 'JainFirst.Floer.V5.Native.polygonBlockSeedAction_mem_selectedParameterClosure_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.polygonBlockSeedAction_mem_selectedParameterClosure_sphereProduct

/-- info: 'JainFirst.Floer.V5.Native.surjective_sphereProductPolygonUniversal_of_selectedAffineSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.surjective_sphereProductPolygonUniversal_of_selectedAffineSection

/-- info: 'JainFirst.Floer.V5.Native.exists_coherentPolygonHamiltonianSeedParameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.exists_coherentPolygonHamiltonianSeedParameters
