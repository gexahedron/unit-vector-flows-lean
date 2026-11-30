module

import JainFirst.Floer.SimplexMaskWeights
import JainFirst.Floer.SimplexMaskStructures
import JainFirst.Floer.ConsecutiveBlockStructures
import JainFirst.Floer.ConsecutiveBlockPolygonData
import JainFirst.Floer.ProjectiveBlockStructures
import JainFirst.Floer.ProjectiveBlockStructureFamilies
import JainFirst.Floer.StructureChartReadback
import JainFirst.NativeInterface.V2.ComponentCalibrationLabels

/-! Axiom checks for the selected stable block data and the signed compatible structures. -/

/--
info: 'JainFirst.Floer.simplexMaskWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.simplexMaskWeight_sum

/--
info: 'JainFirst.Floer.simplexMaskWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.simplexMaskWeight_nonneg

/--
info: 'JainFirst.Floer.simplexMaskWeight_eq_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.simplexMaskWeight_eq_of_disjoint

/--
info: 'JainFirst.Floer.simplexMaskWeight_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.simplexMaskWeight_contDiffAt

/--
info: 'JainFirst.Floer.simplexMaskStructure_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.simplexMaskStructure_compatible

/--
info: 'JainFirst.Floer.simplexMaskStructure_cayley_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.simplexMaskStructure_cayley_of_disjoint

/--
info: 'JainFirst.Floer.simplexMaskStructure_family_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.simplexMaskStructure_family_contMDiffAt

/--
info: 'JainFirst.NativeInterface.V2.blockStructure_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockStructure_compatible

/--
info: 'JainFirst.NativeInterface.V2.blockStructure_toEndomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockStructure_toEndomorphism

/--
info: 'JainFirst.NativeInterface.V2.blockStructure_eq_neck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockStructure_eq_neck

/--
info: 'JainFirst.NativeInterface.V2.blockStructure_family_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockStructure_family_smooth

/--
info: 'JainFirst.NativeInterface.V2.blockStructure_stableNormalizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockStructure_stableNormalizer

/--
info: 'JainFirst.NativeInterface.V2.blockPolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockPolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.blockPolygonData_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockPolygonData_zeroBoundary

/--
info: 'JainFirst.NativeInterface.V2.blockPolygonData_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockPolygonData_boundary

/--
info: 'JainFirst.NativeInterface.V2.blockPolygonData_chart_family_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.blockPolygonData_chart_family_contDiffOn

/--
info: 'JainFirst.NativeInterface.V2.projectiveBlockStructure_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockStructure_contMDiffAt

/--
info: 'JainFirst.NativeInterface.V2.projectiveBlockStructure_family_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.projectiveBlockStructure_family_contMDiffAt

/--
info: 'JainFirst.Floer.structureFamily_contDiffOn_inTangentCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.structureFamily_contDiffOn_inTangentCoordinates

/--
info: 'JainFirst.NativeInterface.V2.ComponentCalibration.gauge_componentLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.ComponentCalibration.gauge_componentLimit
